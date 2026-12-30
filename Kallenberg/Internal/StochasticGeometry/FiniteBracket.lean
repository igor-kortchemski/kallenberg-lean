/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.ItoCanonicalDecomposition
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.StratonovichIntegral
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.AtlasSeries
public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Kallenberg.Internal.StochasticGeometry.EuclideanTests
public import Kallenberg.Internal.StochasticGeometry.IntegralOrder
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff

/-! # Auxiliary results: Independence of finite bracket formulas

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

attribute [local instance] isLocallyFiniteMeasure_pathVariationMeasure

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Stieltjes integrals along continuous paths -/

section Paths

/-- The integral against the zero path is zero. -/
private lemma pathIntegral_zero_integrator (v : ℝ≥0 → ℝ) (t : ℝ≥0) :
    pathIntegral v (fun _ ↦ (0 : ℝ)) t = 0 := by
  simpa using pathIntegral_const_mul_integrator (x := fun _ : ℝ≥0 ↦ (0 : ℝ)) 0 v locallyBoundedVariationOn_zero
    continuous_const.isRightContinuous t

/-- Associativity for continuous integrands. -/
private lemma pathIntegral_assoc {x v u : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ) (hc : Continuous x)
    (hv : Continuous v) (hu : Continuous u) (t : ℝ≥0) :
    pathIntegral u (pathIntegral v x) t = pathIntegral (fun s ↦ u s * v s) x t :=
  pathIntegral_pathIntegral hx hc.isRightContinuous (fun t ↦ hv.integrableOn_Ioc (b := t))
    ((hu.mul hv).integrableOn_Ioc)

/-- If `r · x + h · y = 0`, `p r = p` and `p h = 0`, then `p · x = 0`. -/
private lemma pathIntegral_eq_zero_of_cutoff {p r h x y : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ)
    (hxc : Continuous x) (hy : LocallyBoundedVariationOn y Set.univ) (hyc : Continuous y) (hp : Continuous p)
    (hr : Continuous r) (hh : Continuous h) (h0 : ∀ t, pathIntegral r x t + pathIntegral h y t = 0)
    (hpr : ∀ s, p s * r s = p s) (hph : ∀ s, p s * h s = 0) (t : ℝ≥0) : pathIntegral p x t = 0 := by
  have hix : ∀ t : ℝ≥0, IntegrableOn r (Set.Ioc 0 t) (pathVariationMeasure x) :=
    fun t ↦ hr.integrableOn_Ioc (b := t)
  have hiy : ∀ t : ℝ≥0, IntegrableOn h (Set.Ioc 0 t) (pathVariationMeasure y) :=
    fun t ↦ hh.integrableOn_Ioc (b := t)
  have h1 := pathIntegral_add_integrator (v := p) (t := t)
    (locallyBoundedVariationOn_pathIntegral hx hxc.isRightContinuous hix)
    (continuous_pathIntegral hx hxc hix).isRightContinuous
    (locallyBoundedVariationOn_pathIntegral hy hyc.isRightContinuous hiy)
    (continuous_pathIntegral hy hyc hiy).isRightContinuous
    hp.integrableOn_Ioc hp.integrableOn_Ioc
  rw [show (fun s ↦ pathIntegral r x s + pathIntegral h y s) = fun _ ↦ (0 : ℝ) from funext h0,
    pathIntegral_zero_integrator, pathIntegral_assoc hx hxc hr hp, pathIntegral_assoc hy hyc hh hp,
    show (fun s ↦ p s * r s) = p from funext hpr,
    show (fun s ↦ p s * h s) = fun _ ↦ 0 * (0 : ℝ) from funext fun s ↦ by rw [hph s, zero_mul],
    pathIntegral_const_mul, zero_mul, add_zero] at h1
  exact h1.symm

/-- A finite sum of paths of locally bounded variation has locally bounded variation. -/
private lemma locallyBoundedVariationOn_sum {ι : Type*} (T : Finset ι) {A : ι → ℝ≥0 → ℝ}
    (hA : ∀ i, LocallyBoundedVariationOn (A i) Set.univ) :
    LocallyBoundedVariationOn (fun s ↦ ∑ i ∈ T, A i s) Set.univ := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (locallyBoundedVariationOn_zero (α := ℝ≥0) (s := Set.univ))
  | insert i T hi ih => simpa only [Finset.sum_insert hi] using locallyBoundedVariationOn_add (hA i) ih

end Paths

namespace FiniteBracket

/-! ### Reductions for processes -/

section Processes

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Associativity and summation for Stieltjes integrals of processes:
`g · ∑ i, f i · A i = ∑ i, (g f i) · A i`, at all times together outside one null set, for finitely
many processes with almost surely continuous paths, where the integrators have locally finite
variation. The index type may be empty. -/
theorem reduction {ι : Type*} [Fintype ι] {A f : ι → ℝ≥0 → Ω → ℝ} {g : ℝ≥0 → Ω → ℝ}
    (hA : ∀ i, ∀ᵐ ω ∂P, Continuous fun t ↦ A i t ω) (hAv : ∀ i, HasLocallyFiniteVariation P (A i))
    (hf : ∀ i, ∀ᵐ ω ∂P, Continuous fun t ↦ f i t ω) (hg : ∀ᵐ ω ∂P, Continuous fun t ↦ g t ω) :
    Indistinguishable P (finiteVariationIntegral g fun t ω ↦ ∑ i, finiteVariationIntegral (f i) (A i) t ω)
      fun t ω ↦ ∑ i, finiteVariationIntegral (fun s ω ↦ g s ω * f i s ω) (A i) t ω := by
  filter_upwards [ae_all_iff.2 hA, ae_all_iff.2 hAv, ae_all_iff.2 hf, hg] with ω h1 h2 h3 h4 t
  exact IntegralOrder.weightedSum (fun i s ↦ A i s ω) (fun i s ↦ f i s ω) (fun s ↦ g s ω) h1 h2 h3 h4 t

/-- Associativity for Stieltjes integrals of processes: `g · (f · A) = (g f) · A`, at all times
together outside one null set. -/
theorem association {A f g : ℝ≥0 → Ω → ℝ} (hA : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) (hAv : HasLocallyFiniteVariation P A)
    (hf : ∀ᵐ ω ∂P, Continuous fun t ↦ f t ω) (hg : ∀ᵐ ω ∂P, Continuous fun t ↦ g t ω) :
    Indistinguishable P (finiteVariationIntegral g (finiteVariationIntegral f A))
      (finiteVariationIntegral (fun s ω ↦ g s ω * f s ω) A) := by
  filter_upwards [hA, hAv, hf, hg] with ω h1 h2 h3 h4 t
  exact pathIntegral_assoc h2 h1 h3 h4 t

/-- Replacing the integrator by an indistinguishable process does not change the integral, up to
indistinguishability. -/
theorem congr_integrator {A A' : ℝ≥0 → Ω → ℝ} (g : ℝ≥0 → Ω → ℝ) (h : Indistinguishable P A A') :
    Indistinguishable P (finiteVariationIntegral g A) (finiteVariationIntegral g A') := by
  filter_upwards [h] with ω hω t
  simp only [finiteVariationIntegral]
  rw [show (fun s ↦ A s ω) = fun s ↦ A' s ω from funext hω]

/-- The process `∑ i, f i · A i` is almost surely continuous, `0` at time `0`, and of locally finite
variation. -/
theorem regularity {ι : Type*} [Fintype ι] {A f : ι → ℝ≥0 → Ω → ℝ}
    (hA : ∀ i, ∀ᵐ ω ∂P, Continuous fun t ↦ A i t ω) (hAv : ∀ i, HasLocallyFiniteVariation P (A i))
    (hf : ∀ i, ∀ᵐ ω ∂P, Continuous fun t ↦ f i t ω) :
    (∀ᵐ ω ∂P, Continuous fun t ↦ ∑ i, finiteVariationIntegral (f i) (A i) t ω) ∧
      (∀ᵐ ω ∂P, ∑ i, finiteVariationIntegral (f i) (A i) 0 ω = 0) ∧
        HasLocallyFiniteVariation P fun t ω ↦ ∑ i, finiteVariationIntegral (f i) (A i) t ω := by
  refine ⟨?_, .of_forall fun ω ↦ Finset.sum_eq_zero fun i _ ↦ pathIntegral_zero_time _ _, ?_⟩
  · filter_upwards [ae_all_iff.2 hA, ae_all_iff.2 hAv, ae_all_iff.2 hf] with ω h1 h2 h3
    exact continuous_finsetSum _ fun i _ ↦ continuous_pathIntegral (h2 i) (h1 i) (fun t ↦ (h3 i).integrableOn_Ioc (b := t))
  · filter_upwards [ae_all_iff.2 hA, ae_all_iff.2 hAv, ae_all_iff.2 hf] with ω h1 h2 h3
    exact locallyBoundedVariationOn_sum Finset.univ fun i ↦
      locallyBoundedVariationOn_pathIntegral (h2 i) (h1 i).isRightContinuous (fun t ↦ (h3 i).integrableOn_Ioc (b := t))

/-- Two processes `V` and `V'`, almost surely continuous, `0` at time `0` and of locally finite
variation, are indistinguishable if `p r (X) · V = p r (X) · V'` for all functions `p r` of a
sequence whose partial sums are eventually `1` on every compact set. -/
theorem erase {S : Type*} [TopologicalSpace S] {p : ℕ → S → ℝ} (hp : ∀ r, Continuous (p r))
    (hsum : ∀ K : Set S, IsCompact K → ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ K, (∑ r ∈ Finset.range m, p r x) = 1)
    {X : ℝ≥0 → Ω → S} (hX : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {V V' : ℝ≥0 → Ω → ℝ}
    (hV : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) (hV0 : ∀ᵐ ω ∂P, V 0 ω = 0) (hVv : HasLocallyFiniteVariation P V)
    (hV' : ∀ᵐ ω ∂P, Continuous fun t ↦ V' t ω) (hV'0 : ∀ᵐ ω ∂P, V' 0 ω = 0) (hV'v : HasLocallyFiniteVariation P V')
    (h : ∀ r, Indistinguishable P (finiteVariationIntegral (fun t ω ↦ p r (X t ω)) V)
      (finiteVariationIntegral (fun t ω ↦ p r (X t ω)) V')) : Indistinguishable P V V' := by
  filter_upwards [hX, hV, hV0, hVv, hV', hV'0, hV'v, ae_all_iff.2 h] with ω hXω h1 h2 h3 h1' h2' h3' hω t
  obtain ⟨N, hN⟩ := hsum ((fun s ↦ X s ω) '' Set.Icc 0 t) (isCompact_Icc.image hXω)
  have key : ∀ x : ℝ≥0 → ℝ, Continuous x → x 0 = 0 → LocallyBoundedVariationOn x Set.univ →
      x t = ∑ r ∈ Finset.range N, pathIntegral (fun s ↦ p r (X s ω)) x t := by
    intro x hx hx0 hxv
    rw [← pathIntegral_finset_sum (v := fun r s ↦ p r (X s ω)) _ hxv hx.isRightContinuous
      fun r _ ↦ ((hp r).comp hXω).integrableOn_Ioc,
      pathIntegral_congr x (w := fun _ ↦ 1) fun s _ hs ↦ hN N le_rfl _ ⟨s, ⟨zero_le, hs⟩, rfl⟩,
      (pathIntegral_spec hxv hx.isRightContinuous).2.1, hx0, sub_zero]
  rw [key _ h1 h2 h3, key _ h1' h2' h3']
  exact Finset.sum_congr rfl fun r _ ↦ hω r t

end Processes

/-! ### Smooth functions in local coordinates -/

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Near a compact subset `K` of the domain of local coordinates, a smooth function `f` on `S` is a
smooth function `φ` on the whole space `ℝ^n` of global smooth functions `F i` that agree with the
coordinates near `K`, and on `K` the partial derivatives of `φ` are the values of `df` on the
coordinate frame. -/
theorem exists_extension {n : ℕ} (z : LocalCoordinates I S n) {F : Fin n → C^∞⟮I, S; ℝ⟯} {K : Set S} (hK : IsCompact K)
    (hKz : K ⊆ z.source) (hF : ∀ i, ∀ᶠ y in 𝓝ˢ K, F i y = z y i) (f : C^∞⟮I, S; ℝ⟯) :
    ∃ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ (∀ᶠ y in 𝓝ˢ K, f y = φ fun i ↦ F i y) ∧
      ∀ x ∈ K, ∀ i, partialDeriv i φ (fun k ↦ F k x) = mvfderiv I f x (z.coordVector i x) := by
  let e := z.toOpenPartialHomeomorph
  have hKc : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKz)
  have hKt : e '' K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hKz hx)
  obtain ⟨φ, hφ⟩ := SmoothCutoff.extend 𝓘(ℝ, Fin n → ℝ) hKc e.open_target hKt
    (f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm)
  have hφx : ∀ x ∈ K, ∀ᶠ y in 𝓝 (e x), φ y = f (e.symm y) := fun x hx ↦
    hφ.filter_mono (nhds_le_nhdsSet (Set.mem_image_of_mem e hx))
  refine ⟨φ, φ.contMDiff.contDiff, ?_, fun x hx i ↦ ?_⟩
  · rw [eventually_nhdsSet_iff_forall]
    intro x hx
    have h1 := (e.continuousAt (hKz hx)).eventually (hφx x hx)
    filter_upwards [h1, e.open_source.mem_nhds (hKz hx),
      eventually_all.2 fun i ↦ (hF i).filter_mono (nhds_le_nhdsSet hx)] with y hy1 hy2 hy3
    rw [show (fun i ↦ F i y) = e y from funext hy3, hy1, e.left_inv hy2]
  · have hz : (fun k ↦ F k x) = z x := funext fun k ↦ (hF k).self_of_nhdsSet x hx
    rw [((mvfderiv_coordVector z (hKz hx) i).2 f (f.contMDiff.contMDiffAt.mdifferentiableAt (by simp))),
      hz, LocalCoordinates.coordDeriv, partialDeriv, partialDeriv]
    exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1))
      (show φ =ᶠ[𝓝 (z x)] fun y ↦ f (z.toOpenPartialHomeomorph.symm y) from hφx x hx).fderiv_eq

end Coordinates

/-! ### Comparison of two finite lists -/

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A smooth function of a manifold semimartingale has almost surely continuous paths. -/
theorem continuous_comp {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) (f : C^∞⟮I, S; ℝ⟯) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ f (X t ω) := by
  filter_upwards [hX.continuous] with ω hω
  exact f.contMDiff.continuous.comp hω

/-- Locality of the covariation: if the smooth functions `f` and `g` agree near the compact support
of `p`, then `p(X) · [f(X), Y] = p(X) · [g(X), Y]`. -/
theorem locality (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) {p f g : C^∞⟮I, S; ℝ⟯}
    (hp : HasCompactSupport p) (hfg : ∀ᶠ y in 𝓝ˢ (tsupport p), f y = g y) {Y C D : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (X t ω)) Y C)
    (hD : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ g (X t ω)) Y D) :
    Indistinguishable P (finiteVariationIntegral (fun t ω ↦ p (X t ω)) C) (finiteVariationIntegral (fun t ω ↦ p (X t ω)) D) := by
  obtain ⟨U, hU, hpU, hUe⟩ := mem_nhdsSet_iff_exists.1 hfg
  obtain ⟨r, -, hrU, -, hr1⟩ := SmoothCutoff.cutoff I hp.isCompact hU hpU
  have hY : IsContinuousSemimartingale 𝓕 P Y := by
    obtain ⟨M, A, N, B, -, hYdec, -⟩ := hC
    exact ⟨N, B, hYdec⟩
  let h : C^∞⟮I, S; ℝ⟯ := f - g
  have hh : ∀ y, h y = f y - g y := fun _ ↦ rfl
  have hrh : ∀ y, r y * h y = 0 := by
    intro y
    by_cases hy : y ∈ tsupport r
    · rw [hh, show f y = g y from hUe (hrU hy), sub_self, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hph : ∀ y, p y * h y = 0 := by
    intro y
    by_cases hy : y ∈ tsupport p
    · rw [hh, show f y = g y from hUe (hpU hy), sub_self, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hpr : ∀ y, p y * r y = p y := by
    intro y
    by_cases hy : y ∈ tsupport p
    · rw [show r y = 1 from hr1.self_of_nhdsSet y hy, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hEcov : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ h (X t ω)) Y fun t ω ↦ C t ω - D t ω := by
    have h1 := isSemimartingaleCovariation_linear h𝓕 hC hD 1 (-1)
    refine isSemimartingaleCovariation_congr h𝓕 h1 (.of_forall fun ω t ↦ ?_) (Indistinguishable.refl P _)
      (.of_forall fun ω t ↦ ?_)
    · simp only [hh]
      ring
    · ring
  obtain ⟨R, hR⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 (hX.isContinuousSemimartingale r) hY).1
  have h1 := isSemimartingaleCovariation_mul h𝓕 (hX.isContinuousSemimartingale r) (hX.isContinuousSemimartingale h) hY
    (exists_isSemimartingaleCovariation_and_unique h𝓕 (hX.isContinuousSemimartingale r)
      (hX.isContinuousSemimartingale h)).1.choose_spec hEcov hR
  have h0 : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ r (X t ω) * h (X t ω)) Y fun _ _ ↦ 0 := by
    refine isSemimartingaleCovariation_congr h𝓕 (isSemimartingaleCovariation_linear h𝓕 hC hC 0 0) (.of_forall fun ω t ↦ ?_)
      (Indistinguishable.refl P _) (.of_forall fun ω t ↦ ?_)
    · simp only [hrh]
      ring
    · ring
  have h2 := (exists_isSemimartingaleCovariation_and_unique h𝓕
    (hX.isContinuousSemimartingale (r * h)) hY).2 _ _ h1 h0
  filter_upwards [h2, StochasticEquations.IsSemimartingaleCovariation.continuous (hC), StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hC), StochasticEquations.IsSemimartingaleCovariation.continuous (hD), StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hD),
    StochasticEquations.IsSemimartingaleCovariation.continuous (hR), StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hR), continuous_comp hX p, continuous_comp hX r, continuous_comp hX h]
    with ω hω c1 v1 c2 v2 c3 v3 cp cr ch t
  have h3 := pathIntegral_eq_zero_of_cutoff (locallyBoundedVariationOn_sub v1 v2) (c1.sub c2) v3 c3 cp cr ch hω
    (fun s ↦ hpr (X s ω)) (fun s ↦ hph (X s ω)) t
  rw [pathIntegral_sub_integrator v1 c1.isRightContinuous v2 c2.isRightContinuous
    cp.integrableOn_Ioc cp.integrableOn_Ioc, sub_eq_zero] at h3
  exact h3

/-- Weighted chain rule in one variable: if `f = φ(F)` near the compact support of `p`, then
`p(X) · [f(X), Y] = ∑ i, (p ∂ᵢφ(F))(X) · [F i(X), Y]`. -/
theorem chain (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) {n : ℕ}
    {F : Fin n → C^∞⟮I, S; ℝ⟯} {p f : C^∞⟮I, S; ℝ⟯} (hp : HasCompactSupport p) {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ∀ᶠ y in 𝓝ˢ (tsupport p), f y = φ fun i ↦ F i y) {Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (X t ω)) Y C) {G : Fin n → ℝ≥0 → Ω → ℝ}
    (hG : ∀ i, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ F i (X t ω)) Y (G i)) :
    Indistinguishable P (finiteVariationIntegral (fun t ω ↦ p (X t ω)) C) fun t ω ↦
      ∑ i, finiteVariationIntegral (fun s ω ↦ p (X s ω) * partialDeriv i φ fun k ↦ F k (X s ω)) (G i) t ω := by
  have hY : IsContinuousSemimartingale 𝓕 P Y := by
    obtain ⟨M, A, N, B, -, hYdec, -⟩ := hC
    exact ⟨N, B, hYdec⟩
  have hD := isSemimartingaleCovariation_comp h𝓕 (X := fun t ω k ↦ F k (X t ω))
    (fun i ↦ hX.isContinuousSemimartingale (F i)) (hφ.of_le (by simp)) hY hG
  refine (locality h𝓕 hX (g := smoothComp φ hφ F) hp hf hC hD).trans ?_
  refine reduction (fun i ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hG i)) (fun i ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hG i)) (fun i ↦ ?_)
    (continuous_comp hX p)
  filter_upwards [ae_all_iff.2 fun k ↦ continuous_comp hX (F k)] with ω hω
  exact ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).comp (continuous_pi hω)

/-- Weighted chain rule in both variables: if `f = φ(F)` and `g = ψ(F)` near the compact support of
`p`, then `p(X) · [f(X), g(X)] = ∑ i j, (p ∂ᵢφ(F) ∂ⱼψ(F))(X) · [F i(X), F j(X)]`. -/
theorem chain_two (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) {n : ℕ}
    {F : Fin n → C^∞⟮I, S; ℝ⟯} {p f g : C^∞⟮I, S; ℝ⟯} (hp : HasCompactSupport p) {φ ψ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (hf : ∀ᶠ y in 𝓝ˢ (tsupport p), f y = φ fun i ↦ F i y)
    (hg : ∀ᶠ y in 𝓝ˢ (tsupport p), g y = ψ fun i ↦ F i y) {C : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (X t ω)) (fun t ω ↦ g (X t ω)) C) {G : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hG : ∀ q, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ F q.1 (X t ω)) (fun t ω ↦ F q.2 (X t ω)) (G q)) :
    Indistinguishable P (finiteVariationIntegral (fun t ω ↦ p (X t ω)) C) fun t ω ↦
      ∑ q, finiteVariationIntegral (fun s ω ↦ p (X s ω) *
        (partialDeriv q.1 φ (fun k ↦ F k (X s ω)) * partialDeriv q.2 ψ fun k ↦ F k (X s ω))) (G q) t ω := by
  choose D hD using fun i ↦ (exists_isSemimartingaleCovariation_and_unique h𝓕
    (hX.isContinuousSemimartingale (F i)) (hX.isContinuousSemimartingale g)).1
  have h1 := chain h𝓕 hX hp hφ hf hC hD
  have h2 : ∀ i, _ := fun i ↦ chain h𝓕 hX hp hψ hg (isSemimartingaleCovariation_comm.1 (hD i))
    (G := fun j ↦ G (i, j)) fun j ↦ isSemimartingaleCovariation_comm.1 (hG (i, j))
  filter_upwards [h1, ae_all_iff.2 h2, ae_all_iff.2 fun i ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hD i),
    ae_all_iff.2 fun i ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hD i), ae_all_iff.2 fun q ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hG q),
    ae_all_iff.2 fun q ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hG q), continuous_comp hX p,
    ae_all_iff.2 fun k ↦ continuous_comp hX (F k)] with ω e1 e2 cD vD cG vG cp cF t
  have cφ : ∀ i, Continuous fun s ↦ partialDeriv i φ fun k ↦ F k (X s ω) := fun i ↦
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).comp (continuous_pi cF)
  have cψ : ∀ i, Continuous fun s ↦ partialDeriv i ψ fun k ↦ F k (X s ω) := fun i ↦
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).comp (continuous_pi cF)
  rw [e1 t, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h3 := IntegralOrder.weightedSum (fun j s ↦ G (i, j) s ω)
    (fun j s ↦ p (X s ω) * partialDeriv j ψ fun k ↦ F k (X s ω)) (fun s ↦ partialDeriv i φ fun k ↦ F k (X s ω))
    (fun j ↦ cG (i, j)) (fun j ↦ vG (i, j)) (fun j ↦ cp.mul (cψ j)) (cφ i) t
  have h4 : (pathIntegral (fun s ↦ p (X s ω)) fun s ↦ D i s ω) = fun s ↦ ∑ j,
      pathIntegral (fun s ↦ p (X s ω) * partialDeriv j ψ fun k ↦ F k (X s ω)) (fun s ↦ G (i, j) s ω) s := funext (e2 i)
  rw [← h4, pathIntegral_assoc (vD i) (cD i) cp (cφ i) t] at h3
  simp only [finiteVariationIntegral]
  convert h3 using 2
  · funext s
    ring
  · congr 1
    funext s
    ring

/-- Reduction of a finite list to the coordinate brackets of one patch:
`p(X) · ∑ k, a k(X) · [f k(X), g k(X)] = ∑ i j, (p b(∂ᵢ, ∂ⱼ))(X) · [F i(X), F j(X)]` for
`b = ∑ k, a k (df k ⊗ dg k)`, if `p` has compact support in the domain of the coordinates and the
smooth functions `F i` agree with the coordinates near this support. So the left side depends only
on `b`. -/
theorem patch (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) {n : ℕ} (z : LocalCoordinates I S n)
    {F : Fin n → C^∞⟮I, S; ℝ⟯} {p : C^∞⟮I, S; ℝ⟯} (hp : HasCompactSupport p) (hpz : tsupport p ⊆ z.source)
    (hF : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport p), F i y = z y i) {κ : Type*} [Fintype κ] {a f g : κ → C^∞⟮I, S; ℝ⟯} {C : κ → ℝ≥0 → Ω → ℝ}
    (hC : ∀ k, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f k (X t ω)) (fun t ω ↦ g k (X t ω)) (C k))
    {G : Fin n × Fin n → ℝ≥0 → Ω → ℝ}
    (hG : ∀ q, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ F q.1 (X t ω)) (fun t ω ↦ F q.2 (X t ω)) (G q)) :
    Indistinguishable P
      (finiteVariationIntegral (fun t ω ↦ p (X t ω)) fun t ω ↦ ∑ k, finiteVariationIntegral (fun s ω ↦ a k (X s ω)) (C k) t ω)
      fun t ω ↦ ∑ q, finiteVariationIntegral (fun s ω ↦ p (X s ω) * ∑ k, a k (X s ω) *
        (mvfderiv I (f k) (X s ω) (z.coordVector q.1 (X s ω)) * mvfderiv I (g k) (X s ω) (z.coordVector q.2 (X s ω)))) (G q) t ω := by
  choose φ hφ hfφ hdφ using fun k ↦ exists_extension z hp.isCompact hpz hF (f k)
  choose ψ hψ hgψ hdψ using fun k ↦ exists_extension z hp.isCompact hpz hF (g k)
  have h1 : ∀ k, _ := fun k ↦ chain_two h𝓕 hX hp (hφ k) (hψ k) (hfφ k) (hgψ k) (hC k) hG
  have h2 := reduction (fun k ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hC k)) (fun k ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hC k)) (fun k ↦ continuous_comp hX (a k))
    (continuous_comp hX p)
  have hcoef : ∀ (x : S) (q : Fin n × Fin n), p x * ∑ k, a k x *
      (mvfderiv I (f k) x (z.coordVector q.1 x) * mvfderiv I (g k) x (z.coordVector q.2 x)) =
        ∑ k, a k x * (p x * (partialDeriv q.1 (φ k) (fun i ↦ F i x) * partialDeriv q.2 (ψ k) fun i ↦ F i x)) := by
    intro x q
    by_cases hx : x ∈ tsupport p
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hdφ k x hx, hdψ k x hx]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp only [hcoef]
  filter_upwards [ae_all_iff.2 h1, h2, ae_all_iff.2 fun k ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hC k),
    ae_all_iff.2 fun k ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hC k), ae_all_iff.2 fun q ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hG q),
    ae_all_iff.2 fun q ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hG q), continuous_comp hX p, ae_all_iff.2 fun k ↦ continuous_comp hX (a k),
    ae_all_iff.2 fun k ↦ continuous_comp hX (F k)] with ω e1 e2 cC vC cG vG cp ca cF t
  have cφ : ∀ k i, Continuous fun s ↦ partialDeriv i (φ k) fun l ↦ F l (X s ω) := fun k i ↦
    (((hφ k).continuous_fderiv (by simp)).clm_apply continuous_const).comp (continuous_pi cF)
  have cψ : ∀ k i, Continuous fun s ↦ partialDeriv i (ψ k) fun l ↦ F l (X s ω) := fun k i ↦
    (((hψ k).continuous_fderiv (by simp)).clm_apply continuous_const).comp (continuous_pi cF)
  have cc : ∀ k (q : Fin n × Fin n), Continuous fun s ↦ p (X s ω) *
      (partialDeriv q.1 (φ k) (fun l ↦ F l (X s ω)) * partialDeriv q.2 (ψ k) fun l ↦ F l (X s ω)) := fun k q ↦
    cp.mul ((cφ k q.1).mul (cψ k q.2))
  rw [e2 t]
  simp only [finiteVariationIntegral]
  have h3 : ∀ k, pathIntegral (fun s ↦ p (X s ω) * a k (X s ω)) (fun s ↦ C k s ω) t = ∑ q : Fin n × Fin n,
      pathIntegral (fun s ↦ a k (X s ω) * (p (X s ω) *
        (partialDeriv q.1 (φ k) (fun l ↦ F l (X s ω)) * partialDeriv q.2 (ψ k) fun l ↦ F l (X s ω)))) (fun s ↦ G q s ω) t := by
    intro k
    have h4 := IntegralOrder.weightedSum (fun q s ↦ G q s ω) (fun (q : Fin n × Fin n) s ↦ p (X s ω) *
      (partialDeriv q.1 (φ k) (fun l ↦ F l (X s ω)) * partialDeriv q.2 (ψ k) fun l ↦ F l (X s ω))) (fun s ↦ a k (X s ω))
      cG vG (cc k) (ca k) t
    have h5 : (pathIntegral (fun s ↦ p (X s ω)) fun s ↦ C k s ω) = fun s ↦ ∑ q : Fin n × Fin n,
        pathIntegral (fun s ↦ p (X s ω) * (partialDeriv q.1 (φ k) (fun l ↦ F l (X s ω)) *
          partialDeriv q.2 (ψ k) fun l ↦ F l (X s ω))) (fun s ↦ G q s ω) s := funext (e1 k)
    rw [← h5, pathIntegral_assoc (vC k) (cC k) cp (ca k) t] at h4
    rw [← h4]
    exact pathIntegral_congr _ fun s _ _ ↦ mul_comm _ _
  rw [Finset.sum_congr rfl fun k _ ↦ h3 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact (pathIntegral_finset_sum Finset.univ (v := fun k s ↦ a k (X s ω) * (p (X s ω) *
    (partialDeriv q.1 (φ k) (fun l ↦ F l (X s ω)) * partialDeriv q.2 (ψ k) fun l ↦ F l (X s ω)))) (vG q)
    (cG q).isRightContinuous fun k _ ↦ ((ca k).mul (cc k q)).integrableOn_Ioc).symm

variable [BoundarylessManifold I S] [SecondCountableTopology S]

/-- Comparison of two finite lists: if `∑ k, a k (df k ⊗ dg k) = ∑ l, a' l (df' l ⊗ dg' l)` on `S`,
then `∑ k, a k(X) · [f k(X), g k(X)]` and `∑ l, a' l(X) · [f' l(X), g' l(X)]` are equal almost
surely, at all times together, whatever the versions of the covariations. The index types may be
empty. -/
theorem comparison (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) {κ κ' : Type*} [Fintype κ]
    [Fintype κ'] {a f g : κ → C^∞⟮I, S; ℝ⟯} {a' f' g' : κ' → C^∞⟮I, S; ℝ⟯} {C : κ → ℝ≥0 → Ω → ℝ} {C' : κ' → ℝ≥0 → Ω → ℝ}
    (h : ∀ (x : S) (u v : TangentSpace I x), ∑ k, a k x * (mvfderiv I (f k) x u * mvfderiv I (g k) x v) =
      ∑ l, a' l x * (mvfderiv I (f' l) x u * mvfderiv I (g' l) x v))
    (hC : ∀ k, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f k (X t ω)) (fun t ω ↦ g k (X t ω)) (C k))
    (hC' : ∀ l, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f' l (X t ω)) (fun t ω ↦ g' l (X t ω)) (C' l)) :
    Indistinguishable P (fun t ω ↦ ∑ k, finiteVariationIntegral (fun s ω ↦ a k (X s ω)) (C k) t ω)
      fun t ω ↦ ∑ l, finiteVariationIntegral (fun s ω ↦ a' l (X s ω)) (C' l) t ω := by
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : Nonempty S := ⟨X 0 ω₀⟩
  obtain ⟨p, z, F, -, hp, hF, hsum⟩ := AtlasSeries.atlas (I := I) (S := S)
  obtain ⟨r1, r2, r3⟩ := regularity (fun k ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hC k)) (fun k ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hC k))
    fun k ↦ continuous_comp hX (a k)
  obtain ⟨r1', r2', r3'⟩ := regularity (fun k ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hC' k)) (fun k ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hC' k))
    fun k ↦ continuous_comp hX (a' k)
  refine erase (fun r ↦ (p r).contMDiff.continuous) hsum hX.continuous r1 r2 r3 r1' r2' r3' fun r ↦ ?_
  choose G hG using fun q : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ↦
    (exists_isSemimartingaleCovariation_and_unique h𝓕 (hX.isContinuousSemimartingale (F r q.1))
      (hX.isContinuousSemimartingale (F r q.2))).1
  have h1 := patch h𝓕 hX (z r) (hp r).1 (hp r).2 (hF r) (a := a) hC hG
  have h2 := patch h𝓕 hX (z r) (hp r).1 (hp r).2 (hF r) (a := a') hC' hG
  simp only [h] at h1
  exact h1.trans h2.symm

/-- The explicit process `∑ k, a k(X) · [f k(X), g k(X)]` is a version of the covariation process
`b[X]`, if `b = ∑ k, a k (df k ⊗ dg k)`. The index type is any finite type, and `b` need not be
given as a smooth form. -/
theorem isManifoldCovariation_sum (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {κ : Type*} [Fintype κ] {a f g : κ → C^∞⟮I, S; ℝ⟯}
    {C : κ → ℝ≥0 → Ω → ℝ}
    (hb : ∀ (x : S) (u v : TangentSpace I x), b x u v = ∑ k, a k x * (mvfderiv I (f k) x u * mvfderiv I (g k) x v))
    (hC : ∀ k, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f k (X t ω)) (fun t ω ↦ g k (X t ω)) (C k)) :
    IsManifoldCovariation I 𝓕 P X b fun t ω ↦ ∑ k, finiteVariationIntegral (fun s ω ↦ a k (X s ω)) (C k) t ω := by
  obtain ⟨r1, r2, r3⟩ := regularity (fun k ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hC k)) (fun k ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hC k))
    fun k ↦ continuous_comp hX (a k)
  refine ⟨hX, fun t ↦ ?_, r1, r2, r3, fun N k a' f' g' C' hk hC' ↦ ?_⟩
  · refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
    have h1 := Internal.StochasticEquations.isSemimartingaleIntegral_of_finiteVariation h𝓕 (isContinuousSemimartingaleDecomposition_of_covariation (hC i))
      (IsContinuousSemimartingale.adapted (hX.isContinuousSemimartingale (a i))) (continuous_comp hX (a i))
    exact IsContinuousSemimartingale.adapted (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 h1).2 t
  · refine (reduction (fun i ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hC i)) (fun i ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hC i)) (fun i ↦ continuous_comp hX (a i))
      (continuous_comp hX k)).trans ?_
    refine comparison h𝓕 hX (a := fun i ↦ k * a i) (fun x u v ↦ ?_) hC hC'
    rw [← hk x u v, hb x u v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] [IsProbabilityMeasure P] [𝓕.IsRightContinuous] [BoundarylessManifold I S]
  [SecondCountableTopology S] in
/-- An adapted process that is indistinguishable from a version of `b[X]` is a version of `b[X]`. -/
theorem congr {X : ℝ≥0 → Ω → S} {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {V V' : ℝ≥0 → Ω → ℝ}
    (hV : IsManifoldCovariation I 𝓕 P X b V) (hV' : Adapted 𝓕 V') (h : Indistinguishable P V' V) :
    IsManifoldCovariation I 𝓕 P X b V' := by
  refine ⟨hV.isManifoldSemimartingale, hV', ?_, ?_, ?_, fun N k a f g C hk hC ↦
    (congr_integrator _ h).trans (hV.integral_eq N k a f g C hk hC)⟩
  · filter_upwards [hV.continuous, h] with ω h1 h2
    rwa [show (fun t ↦ V' t ω) = fun t ↦ V t ω from funext h2]
  · filter_upwards [hV.zero, h] with ω h1 h2
    rw [h2 0, h1]
  · filter_upwards [hV.hasLocallyFiniteVariation, h] with ω h1 h2
    rwa [show (fun t ↦ V' t ω) = fun t ↦ V t ω from funext h2]

end Comparison

end FiniteBracket

section Covariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], formula (2) of Chapter 35: if `b = ∑_i a_i (df_i ⊗ dg_i)`, then
`b[X] = ∑_i a_i(X) · [f_i(X), g_i(X)]`. The covariations `C i = [f_i(X), g_i(X)]` exist. As the left
side does not depend on the representation of `b`, neither does the right side. -/
theorem isManifoldCovariation_iff_of_eq_sum (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    {b : SmoothBilinearForm I S} {N : ℕ} {a f g : Fin N → C^∞⟮I, S; ℝ⟯}
    (hb : ∀ (x : S) (u v : TangentSpace I x), b x u v = ∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v)) :
    (∀ i, ∃ C, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f i (X t ω)) (fun t ω ↦ g i (X t ω)) C) ∧
      ∀ C : Fin N → ℝ≥0 → Ω → ℝ, (∀ i, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f i (X t ω)) (fun t ω ↦ g i (X t ω)) (C i)) →
        ∀ V, IsManifoldCovariation I 𝓕 P X b V ↔
          Adapted 𝓕 V ∧ Indistinguishable P V fun t ω ↦ ∑ i, finiteVariationIntegral (fun s ω ↦ a i (X s ω)) (C i) t ω := by
  refine ⟨fun i ↦ (exists_isSemimartingaleCovariation_and_unique h𝓕 (hX.isContinuousSemimartingale (f i))
    (hX.isContinuousSemimartingale (g i))).1, fun C hC V ↦ ⟨fun hV ↦ ⟨hV.adapted, ?_⟩, fun hV ↦
      FiniteBracket.congr (FiniteBracket.isManifoldCovariation_sum h𝓕 hX hb hC) hV.1 hV.2⟩⟩
  have h1 := hV.integral_eq N 1 a f g C (fun x u v ↦ by
    rw [← hb x u v]
    exact one_mul _) hC
  filter_upwards [h1, hV.continuous, hV.zero, hV.hasLocallyFiniteVariation] with ω e1 e2 e3 e4 t
  rw [← e1 t]
  have h2 := (pathIntegral_spec e4 e2.isRightContinuous).2.1 t
  rw [e3, sub_zero] at h2
  exact h2.symm

end Covariation

end Kallenberg.Internal.StochasticGeometry
