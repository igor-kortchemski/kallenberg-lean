/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.Contraction
public import Kallenberg.Internal.Feller.GeneratorCores
public import Kallenberg.Internal.Feller.SemigroupUniqueness
public import Kallenberg.Internal.Feller.ResolventRangeDensity
public import Kallenberg.Internal.Feller.GeneratorResolvent
public import Kallenberg.Internal.Feller.SemigroupContinuityEquations

/-! # Auxiliary results ([kallenberg2021], 17.26 and 17.27)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Perturbation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- A linear map with a linear growth bound sends Cauchy sequences to Cauchy sequences. -/
private lemma cauchySeq_of_norm_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℕ → E} (hu : CauchySeq u) (L : E →ₗ[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ x, ‖L x‖ ≤ C * ‖x‖) : CauchySeq (fun n ↦ L (u n)) := by
  rw [Metric.cauchySeq_iff] at hu ⊢
  intro ε hε
  have hCp : 0 < C + 1 := by linarith
  obtain ⟨N, hN⟩ := hu (ε / (C + 1)) (div_pos hε hCp)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h1 : ‖L (u m) - L (u n)‖ ≤ C * ‖u m - u n‖ := by
    rw [← map_sub]
    exact hL (u m - u n)
  have h2 : ‖u m - u n‖ < ε / (C + 1) := by
    simpa [dist_eq_norm] using hN m hm n hn
  calc
    dist (L (u m)) (L (u n)) = ‖L (u m) - L (u n)‖ := dist_eq_norm _ _
    _ ≤ C * ‖u m - u n‖ := h1
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h2.le hC
    _ < ε := by
      have hlt : C / (C + 1) < 1 := by
        rw [div_lt_one hCp]
        linarith
      calc C * (ε / (C + 1)) = (C / (C + 1)) * ε := by ring
        _ < 1 * ε := mul_lt_mul_of_pos_right hlt hε
        _ = ε := one_mul ε

/-- An operator equal to a bounded operator restricted to the whole space takes the same
values on its domain. -/
private lemma apply_eq_of_eq_toPMap_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →ₗ.[ℝ] E} {B : E →L[ℝ] E} (hB : A = (B : E →ₗ[ℝ] E).toPMap ⊤)
    {x : E} (hx : x ∈ A.domain) : A ⟨x, hx⟩ = B x := by
  have h := (LinearPMap.ext_iff.mp hB).2 (x := x) (hf := hx) (hg := by simp)
  rw [h]
  change B x = B x
  rfl

/-- An operator equal to a bounded operator restricted to the whole space has full domain. -/
private lemma mem_domain_of_eq_toPMap_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →ₗ.[ℝ] E} {B : E →L[ℝ] E} (hB : A = (B : E →ₗ[ℝ] E).toPMap ⊤) (x : E) :
    x ∈ A.domain := by
  rw [hB]
  simp

/-- [kallenberg2021], before Lemma 17.26: the generator `A` of a Feller semigroup is bounded on its
domain iff it is a bounded operator defined on the whole space `C₀(S)`. So the two possible readings
of "`A` is bounded" agree. -/
theorem semigroupGenerator_bounded_iff (hT : IsFellerSemigroup T) :
    (∃ C : ℝ, ∀ f : (semigroupGenerator T).domain, ‖semigroupGenerator T f‖ ≤ C * ‖(f : C₀(S, ℝ))‖) ↔
      ∃ B : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), semigroupGenerator T = (B : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤ := by
  constructor
  · rintro ⟨C, hC⟩
    let A := semigroupGenerator T
    have hAclosed : A.IsClosed := isClosed_semigroupGenerator hT
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    have hbound : ∀ f : A.domain, ‖A f‖ ≤ max C 0 * ‖(f : C₀(S, ℝ))‖ := fun f ↦
      (hC f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hmem : ∀ f : C₀(S, ℝ), f ∈ A.domain := by
      intro f
      have hfcl : f ∈ closure (A.domain : Set C₀(S, ℝ)) :=
        dense_domain_semigroupGenerator hT f
      obtain ⟨u, hu_mem, hu⟩ := mem_closure_iff_seq_limit.mp hfcl
      have hucauchy : CauchySeq (fun n ↦ (⟨u n, hu_mem n⟩ : A.domain)) := by
        have hu_cauchy : CauchySeq u := hu.cauchySeq
        rw [Metric.cauchySeq_iff] at hu_cauchy ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hu_cauchy ε hε
        exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
      have hL_cauchy : CauchySeq (fun n ↦ A ⟨u n, hu_mem n⟩) :=
        cauchySeq_of_norm_sub_le hucauchy A.toFun hC0 hbound
      obtain ⟨k, hk⟩ := cauchySeq_tendsto_of_complete hL_cauchy
      have hprod : Tendsto (fun n ↦ (u n, A ⟨u n, hu_mem n⟩)) atTop (𝓝 (f, k)) :=
        hu.prodMk_nhds hk
      have hgraph : (f, k) ∈ A.graph :=
        hAclosed.mem_of_tendsto hprod
          (Eventually.of_forall fun n ↦ LinearPMap.mem_graph A ⟨u n, hu_mem n⟩)
      exact LinearPMap.mem_domain_of_mem_graph hgraph
    let L : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ) :=
      { toFun := fun f ↦ A ⟨f, hmem f⟩
        map_add' := fun f g ↦ by
          have hsub : (⟨f + g, hmem (f + g)⟩ : A.domain) =
              (⟨f, hmem f⟩ : A.domain) + ⟨g, hmem g⟩ := Subtype.ext rfl
          simp only [hsub, LinearPMap.map_add]
        map_smul' := fun c f ↦ by
          have hsub : (⟨c • f, hmem (c • f)⟩ : A.domain) =
              c • (⟨f, hmem f⟩ : A.domain) := Subtype.ext rfl
          simp only [hsub, LinearPMap.map_smul, RingHom.id_apply] }
    let B : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) :=
      L.mkContinuous (max C 0) (fun f ↦ hbound ⟨f, hmem f⟩)
    refine ⟨B, LinearPMap.ext ?_ ?_⟩
    · have hdom : A.domain = ⊤ := eq_top_iff.mpr (fun x _ ↦ hmem x)
      rw [LinearMap.toPMap_domain, hdom]
    · intro x hf hg
      change A ⟨x, hf⟩ = B x
      exact congrArg A (Subtype.ext rfl)
  · rintro ⟨B, hB⟩
    refine ⟨‖B‖, fun f ↦ ?_⟩
    have h := (LinearPMap.ext_iff.mp hB).2 (x := (f : C₀(S, ℝ))) (hf := f.2)
      (hg := by simp)
    have hf : semigroupGenerator T f = B (f : C₀(S, ℝ)) := by
      rw [h]
      change B (f : C₀(S, ℝ)) = B (f : C₀(S, ℝ))
      rfl
    rw [hf]
    exact B.le_opNorm (f : C₀(S, ℝ))

/-- [kallenberg2021], Lemma 17.26: let `T` and `T'` be Feller semigroups with generators `(A, 𝒟)`
and `A'`, where `A'` is bounded, that is a bounded operator `B` on the whole space `C₀(S)`. For
`f ∈ 𝒟` and `t ≥ 0`, `‖T_t f - T'_t f‖ ≤ ∫_0^t ‖(A - A') T_s f‖ ds`. Here `T_s f ∈ 𝒟` for all `s`,
and `s ↦ (A - A') T_s f` is continuous in norm, so that the integral exists. -/
theorem norm_sub_le_integral_norm_generator_sub (hT : IsFellerSemigroup T) (hT' : IsFellerSemigroup T')
    {B : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hB : semigroupGenerator T' = (B : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤)
    (f : (semigroupGenerator T).domain) :
    ∃ h : ∀ s, T s f ∈ (semigroupGenerator T).domain,
      Continuous (fun s ↦ semigroupGenerator T ⟨T s f, h s⟩ - B (T s f)) ∧
        ∀ t : ℝ≥0, ‖T t f - T' t f‖ ≤ ∫ s in Set.Iic t, ‖semigroupGenerator T ⟨T s f, h s⟩ - B (T s f)‖ ∂lebesgueNNReal := by
  let h : ∀ s : ℝ≥0, T s f ∈ (semigroupGenerator T).domain :=
    fun s ↦ (semigroupGenerator_comm hT s f).choose
  have hAeq : ∀ s : ℝ≥0, semigroupGenerator T ⟨T s f, h s⟩ = T s (semigroupGenerator T f) :=
    fun s ↦ (semigroupGenerator_comm hT s f).choose_spec
  have hAorbit_cont : Continuous (fun s : ℝ↦ semigroupGenerator T ⟨T s.toNNReal f, h s.toNNReal⟩) := by
    have := ((continuous_and_sub_eq_integral hT).1 (semigroupGenerator T f)).comp continuous_real_toNNReal
    refine this.congr fun s ↦ ?_
    exact (hAeq s.toNNReal).symm
  have hTortbit_cont : Continuous (fun s : ℝ ↦ T s.toNNReal f) :=
    ((continuous_and_sub_eq_integral hT).1 f).comp continuous_real_toNNReal
  have hcont : Continuous (fun s : ℝ≥0 ↦ semigroupGenerator T ⟨T s f, h s⟩ - B (T s f)) := by
    have h1 : Continuous (fun s : ℝ≥0 ↦ T s (semigroupGenerator T f)) :=
      (continuous_and_sub_eq_integral hT).1 (semigroupGenerator T f)
    have h2 : Continuous (fun s : ℝ≥0 ↦ B (T s f)) :=
      B.continuous.comp ((continuous_and_sub_eq_integral hT).1 f)
    refine (h1.sub h2).congr fun s ↦ ?_
    change T s (semigroupGenerator T f) - B (T s f) =
      semigroupGenerator T ⟨T s f, h s⟩ - B (T s f)
    rw [(hAeq s).symm]
  refine ⟨h, hcont, fun t ↦ ?_⟩
  have hmemT' : ∀ s : ℝ≥0, s ≤ t → T s f ∈ (semigroupGenerator T').domain :=
    fun s _ ↦ mem_domain_of_eq_toPMap_top hB (T s f)
  let φ : ℝ → C₀(S, ℝ) := fun s ↦ T' (t - s).toNNReal (T s.toNNReal f)
  obtain ⟨hφcont, hφ0, hφt, hφderiv⟩ := hasDerivWithinAt_interpolation hT hT' f t hmemT'
  let ψ : ℝ → C₀(S, ℝ) := fun s ↦ T' (t - s).toNNReal
    (semigroupGenerator T ⟨T s.toNNReal f, h s.toNNReal⟩ - B (T s.toNNReal f))
  have hψcont : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro s₀
    have htime : Tendsto (fun s : ℝ ↦ (t - s).toNNReal) (𝓝 s₀) (𝓝 ((t - s₀).toNNReal)) :=
      (continuous_real_toNNReal.tendsto ((t : ℝ) - s₀)).comp
        ((continuous_const.sub continuous_id).tendsto s₀)
    have harg : Continuous (fun s : ℝ ↦
        semigroupGenerator T ⟨T s.toNNReal f, h s.toNNReal⟩ - B (T s.toNNReal f)) :=
      hAorbit_cont.sub (B.continuous.comp hTortbit_cont)
    exact tendsto_apply_of_tendsto hT' htime harg.continuousAt
  have hψderiv : ∀ s ∈ Set.Ioo (0 : ℝ) (t : ℝ),
      HasDerivWithinAt φ (ψ s) (Set.Ioi s) s := by
    intro s hs
    have hsIco : s ∈ Set.Ico (0 : ℝ) t := ⟨hs.1.le, hs.2⟩
    have hd := (hφderiv s hsIco).mono Set.Ioi_subset_Ici_self
    have h1 : semigroupGenerator T ⟨T s.toNNReal f, (semigroupGenerator_comm hT s.toNNReal f).choose⟩ =
        semigroupGenerator T ⟨T s.toNNReal f, h s.toNNReal⟩ :=
      congrArg (semigroupGenerator T) (Subtype.ext rfl)
    have h2 : semigroupGenerator T' ⟨T s.toNNReal f,
        hmemT' s.toNNReal ((Real.toNNReal_le_iff_le_coe).mpr hs.2.le)⟩ =
        B (T s.toNNReal f) :=
      apply_eq_of_eq_toPMap_top hB _
    simpa only [ψ, h1, h2] using hd
  let θ : ℝ → ℝ := fun s ↦
    ‖semigroupGenerator T ⟨T s.toNNReal f, h s.toNNReal⟩ - B (T s.toNNReal f)‖
  have hθcont : Continuous θ :=
    (hAorbit_cont.sub (B.continuous.comp hTortbit_cont)).norm
  have hfund : (∫ y in (0 : ℝ)..(t : ℝ), ψ y) = T t f - T' t f := by
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right hφcont.continuousOn
      (by simpa [min_eq_left t.coe_nonneg, max_eq_right t.coe_nonneg] using hψderiv)
      (hψcont.intervalIntegrable 0 t)
    dsimp only at hφt hφ0
    rw [h, hφt, hφ0]
  have hψ_le : (∫ y in (0 : ℝ)..(t : ℝ), ‖ψ y‖) ≤ ∫ y in (0 : ℝ)..(t : ℝ), θ y := by
    refine intervalIntegral.integral_mono_on t.coe_nonneg
      (hψcont.norm.intervalIntegrable 0 t) (hθcont.intervalIntegrable 0 t) ?_
    intro x _
    calc
      ‖ψ x‖ = ‖T' (t - x).toNNReal
          (semigroupGenerator T ⟨T x.toNNReal f, h x.toNNReal⟩ - B (T x.toNNReal f))‖ := rfl
      _ ≤ ‖T' (t - x).toNNReal‖ *
          ‖semigroupGenerator T ⟨T x.toNNReal f, h x.toNNReal⟩ - B (T x.toNNReal f)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * θ x := by
        gcongr
        exact hT'.norm_le_one _
      _ = θ x := one_mul _
  have hconvert : (∫ y in (0 : ℝ)..(t : ℝ), θ y) =
      ∫ s in Set.Iic t, ‖semigroupGenerator T ⟨T s f, h s⟩ - B (T s f)‖ ∂lebesgueNNReal := by
    let θ' : ℝ≥0 → ℝ := fun s ↦
      ‖semigroupGenerator T ⟨T s f, h s⟩ - B (T s f)‖
    have h := integral_indicator_Iic_lebesgueNNReal (g := θ) t
    have hfun : (fun s : ℝ≥0 ↦ (Set.Iic t).indicator (fun s : ℝ≥0 ↦ θ (s : ℝ)) s) =
        (Set.Iic t).indicator θ' := by
      funext s
      simp only [Set.indicator_apply, θ, θ', Real.toNNReal_coe]
    rw [hfun, integral_indicator measurableSet_Iic] at h
    exact h.symm
  calc
    ‖T t f - T' t f‖ = ‖∫ y in (0 : ℝ)..(t : ℝ), ψ y‖ := by rw [hfund]
    _ ≤ ∫ y in (0 : ℝ)..(t : ℝ), ‖ψ y‖ :=
      intervalIntegral.norm_integral_le_integral_norm t.coe_nonneg
    _ ≤ ∫ y in (0 : ℝ)..(t : ℝ), θ y := hψ_le
    _ = ∫ s in Set.Iic t, ‖semigroupGenerator T ⟨T s f, h s⟩ - B (T s f)‖ ∂lebesgueNNReal :=
      hconvert

/-- [kallenberg2021], Lemma 17.27: let `A` and `A_n` be the generators of Feller semigroups `T` and
`T_n` on `C₀(S)`, and let `D` be a core for `A`. Assume condition (i) of Theorem 17.25: for any
`f ∈ D` there are `f_n` in the domain of `A_n` with `f_n → f` and `A_n f_n → A f`. Then the Yosida
approximations converge strongly: `A_n^λ f → A^λ f` in norm, for every `λ > 0` and every
`f ∈ C₀(S)`. -/
theorem tendsto_yosidaApprox_of_approximatedOn {Tn : ℕ → ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hT : IsFellerSemigroup T)
    (hTn : ∀ n, IsFellerSemigroup (Tn n)) {D : Submodule ℝ C₀(S, ℝ)} (hD : (semigroupGenerator T).HasCore D)
    (h : LinearPMap.ApproximatedOn (fun n ↦ semigroupGenerator (Tn n)) (semigroupGenerator T) D) {lam : ℝ} (hlam : 0 < lam)
    (f : C₀(S, ℝ)) : Tendsto (fun n ↦ yosidaApprox (Tn n) lam f) atTop (𝓝 (yosidaApprox T lam f)) := by
  let A := semigroupGenerator T
  let L : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) := lam • fellerResolvent T lam
  let Ln : ℕ → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) := fun n ↦ lam • fellerResolvent (Tn n) lam
  have hLn_norm : ∀ n, ‖Ln n‖ ≤ 1 := fun n ↦
    ((smul_fellerResolvent_injective_contraction_tendsto (hTn n)).1 lam hlam).2.1
  have hL_norm : ‖L‖ ≤ 1 :=
    ((smul_fellerResolvent_injective_contraction_tendsto hT).1 lam hlam).2.1
  have hdense : Dense (Set.range fun g : D ↦ lam • (g : C₀(S, ℝ)) - A ⟨g, hD.le_domain g.2⟩) :=
    (hasCore_semigroupGenerator_iff_dense hT hlam hD.le_domain).mp hD
  have hconv_range : ∀ g ∈ Set.range (fun g : D ↦ lam • (g : C₀(S, ℝ)) - A ⟨g, hD.le_domain g.2⟩),
      Tendsto (fun n ↦ Ln n g) atTop (𝓝 (L g)) := by
    rintro _ ⟨g₀, rfl⟩
    let gD : A.domain := ⟨g₀, hD.le_domain g₀.2⟩
    obtain ⟨u, hu, hAu⟩ := h gD g₀.2
    let gn : ℕ → C₀(S, ℝ) := fun n ↦
      lam • (u n : C₀(S, ℝ)) - semigroupGenerator (Tn n) (u n)
    have hgn : Tendsto gn atTop (𝓝 (lam • (g₀ : C₀(S, ℝ)) - A gD)) := by
      have h1 : Tendsto (fun n ↦ lam • (u n : C₀(S, ℝ))) atTop (𝓝 (lam • (g₀ : C₀(S, ℝ)))) :=
        hu.const_smul lam
      have h2 : Tendsto (fun n ↦ semigroupGenerator (Tn n) (u n)) atTop (𝓝 (A gD)) := hAu
      exact h1.sub h2
    have hRgn : ∀ n, fellerResolvent (Tn n) lam (gn n) = (u n : C₀(S, ℝ)) := by
      intro n
      exact (fellerResolvent_eq_iff (hTn n) hlam (u n) (gn n)).mpr rfl
    have hRg : fellerResolvent T lam (lam • (g₀ : C₀(S, ℝ)) - A gD) = (g₀ : C₀(S, ℝ)) := by
      exact (fellerResolvent_eq_iff hT hlam gD _).mpr rfl
    have hdiff : ∀ n, Ln n (lam • (g₀ : C₀(S, ℝ)) - A gD) - L (lam • (g₀ : C₀(S, ℝ)) - A gD) =
        Ln n ((lam • (g₀ : C₀(S, ℝ)) - A gD) - gn n) +
          lam • ((u n : C₀(S, ℝ)) - (g₀ : C₀(S, ℝ))) := by
      intro n
      have hlin : fellerResolvent (Tn n) lam (lam • (g₀ : C₀(S, ℝ)) - A gD) =
          fellerResolvent (Tn n) lam ((lam • (g₀ : C₀(S, ℝ)) - A gD) - gn n) +
            (u n : C₀(S, ℝ)) := by
        have hsplit : (lam • (g₀ : C₀(S, ℝ)) - A gD) =
            ((lam • (g₀ : C₀(S, ℝ)) - A gD) - gn n) + gn n := by abel
        conv_lhs => rw [hsplit]
        rw [map_add, hRgn n]
      simp only [Ln, L, smul_apply, hlin, hRg, smul_add, smul_sub]
      abel
    have hterm1 : Tendsto (fun n ↦ Ln n ((lam • (g₀ : C₀(S, ℝ)) - A gD) - gn n)) atTop (𝓝 0) := by
      have hbound : ∀ n, ‖Ln n ((lam • (g₀ : C₀(S, ℝ)) - A gD) - gn n)‖ ≤
          ‖(lam • (g₀ : C₀(S, ℝ)) - A gD) - gn n‖ := by
        intro n
        calc
          ‖Ln n ((lam • (g₀ : C₀(S, ℝ)) - A gD) - gn n)‖
              ≤ ‖Ln n‖ * ‖(lam • (g₀ : C₀(S, ℝ)) - A gD) - gn n‖ := (Ln n).le_opNorm _
          _ ≤ 1 * ‖(lam • (g₀ : C₀(S, ℝ)) - A gD) - gn n‖ :=
            mul_le_mul_of_nonneg_right (hLn_norm n) (norm_nonneg _)
          _ = ‖(lam • (g₀ : C₀(S, ℝ)) - A gD) - gn n‖ := one_mul _
      have hnorm : Tendsto (fun n ↦ ‖(lam • (g₀ : C₀(S, ℝ)) - A gD) - gn n‖) atTop (𝓝 0) := by
        have hconst : Tendsto (fun _ : ℕ ↦ (lam • (g₀ : C₀(S, ℝ)) - A gD)) atTop
            (𝓝 (lam • (g₀ : C₀(S, ℝ)) - A gD)) := tendsto_const_nhds
        have hsub : Tendsto (fun n ↦ (lam • (g₀ : C₀(S, ℝ)) - A gD) - gn n) atTop (𝓝 0) := by
          simpa using hconst.sub hgn
        have h := hsub.norm
        simpa using h
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun n ↦ norm_nonneg _) hbound hnorm)
    have hterm2 : Tendsto (fun n ↦ lam • ((u n : C₀(S, ℝ)) - (g₀ : C₀(S, ℝ)))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦ (u n : C₀(S, ℝ)) - (g₀ : C₀(S, ℝ))) atTop (𝓝 0) := by
        have hconst : Tendsto (fun _ : ℕ ↦ (gD : C₀(S, ℝ))) atTop (𝓝 (gD : C₀(S, ℝ))) :=
          tendsto_const_nhds
        have h := hu.sub hconst
        simpa [gD] using h
      simpa using hsub.const_smul lam
    have hsum := hterm1.add hterm2
    rw [add_zero] at hsum
    have hconv_diff : Tendsto (fun n ↦
        Ln n (lam • (g₀ : C₀(S, ℝ)) - A gD) - L (lam • (g₀ : C₀(S, ℝ)) - A gD))
        atTop (𝓝 0) :=
      hsum.congr fun n ↦ (hdiff n).symm
    have hconv : Tendsto (fun n ↦ Ln n (lam • (g₀ : C₀(S, ℝ)) - A gD)) atTop
        (𝓝 (L (lam • (g₀ : C₀(S, ℝ)) - A gD))) := by
      have hconst : Tendsto (fun _ : ℕ ↦ L (lam • (g₀ : C₀(S, ℝ)) - A gD)) atTop
          (𝓝 (L (lam • (g₀ : C₀(S, ℝ)) - A gD))) := tendsto_const_nhds
      have h := hconv_diff.add hconst
      simpa only [zero_add, sub_add_cancel] using h
    exact hconv
  have hconv_all : ∀ g : C₀(S, ℝ), Tendsto (fun n ↦ Ln n g) atTop (𝓝 (L g)) :=
    fun g ↦ tendsto_apply_of_dense_of_norm_le_one hLn_norm hL_norm hdense hconv_range g
  have hsub : Tendsto (fun n ↦ Ln n f - f) atTop (𝓝 (L f - f)) :=
    (hconv_all f).sub tendsto_const_nhds
  have hmul : Tendsto (fun n ↦ lam • (Ln n f - f)) atTop (𝓝 (lam • (L f - f))) :=
    hsub.const_smul lam
  have hyosi : (fun n ↦ yosidaApprox (Tn n) lam f) = fun n ↦ lam • (Ln n f - f) := by
    funext n
    simp only [yosidaApprox, Ln, smul_apply, sub_apply, ContinuousLinearMap.id_apply]
  have hyosi_lim : yosidaApprox T lam f = lam • (L f - f) := by
    simp only [yosidaApprox, L, smul_apply, sub_apply, ContinuousLinearMap.id_apply]
  rw [hyosi, hyosi_lim]
  exact hmul

end Kallenberg.Internal.Feller
