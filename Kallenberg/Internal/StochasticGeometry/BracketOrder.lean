/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.Internal.StochasticGeometry.GradientField
-- `import all` for the private `bilinearForm_frame_apply`
import all Kallenberg.Internal.StochasticGeometry.GradientField
import Kallenberg.StochasticGeometry.ManifoldIntegrals
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Kallenberg.Internal.StochasticGeometry.FormBundles
import Kallenberg.Internal.StochasticGeometry.FiniteBracket
import Kallenberg.Internal.StochasticGeometry.BracketVersions
import Kallenberg.Internal.StochasticCalculus.Zero

/-! # Auxiliary results: Local comparison by positive forms

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TraceClocks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.BracketOrder

section LocalDominance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

local instance bracketOrderProperSpace : ProperSpace E := FiniteDimensional.proper ℝ E

private noncomputable def frameBilinear (x : S) (F : SmoothBilinearForm I S) :
    S → E →L[ℝ] E →L[ℝ] ℝ :=
  fun y ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : S ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x ⟨y, F y⟩).2

private noncomputable def localComparison (B D R : S → E →L[ℝ] E →L[ℝ] ℝ) (δ : ℝ)
    (q : S × E) : ℝ :=
  |B q.1 q.2 q.2 - D q.1 q.2 q.2| - δ * R q.1 q.2 q.2

omit [FiniteDimensional ℝ E] in
private lemma continuous_eval_bilinear :
    Continuous (fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E => q.1 q.2 q.2) := by
  have h1 : Continuous (fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E => q.1 q.2) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ)).continuous
  have h2 : Continuous (fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E => (q.1 q.2, q.2)) :=
    h1.prodMk continuous_snd
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.comp h2

omit [FiniteDimensional ℝ E] in
private lemma eval_smul_smul (L : E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (v : E) :
    L (c • v) (c • v) = c * c * L v v := by
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

-- The local frame, sphere compactness and finite subcover require additional elaboration budget.
private lemma exists_local_dominance (ρ : SmoothRiemannianMetric I S) (b d : SmoothBilinearForm I S)
    {x : S} (hx : ∀ u : TangentSpace I x, b x u u = d x u u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ u : TangentSpace I y,
      |b y u u - d y u u| ≤ (ε / 2) * ρ.inner y u u := by
  classical
  let e := trivializationAt E (TangentSpace I) x
  have hxbase : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  let Bfun := frameBilinear (E := E) (I := I) x b
  let Dfun := frameBilinear (E := E) (I := I) x d
  let Rfun := frameBilinear (E := E) (I := I) x ⟨ρ.inner, ρ.contMDiff⟩
  have hB_cont : ContinuousAt Bfun x :=
    ((Bundle.contMDiffAt_section (E := fun z : S ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x).1
      (b.contMDiff x)).continuousAt
  have hD_cont : ContinuousAt Dfun x :=
    ((Bundle.contMDiffAt_section (E := fun z : S ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x).1
      (d.contMDiff x)).continuousAt
  have hR_cont : ContinuousAt Rfun x :=
    ((Bundle.contMDiffAt_section (E := fun z : S ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x).1
      (ρ.contMDiff x)).continuousAt
  have heval := continuous_eval_bilinear (E := E)
  have hB_joint (v : E) : ContinuousAt (fun q : S × E => Bfun q.1 q.2 q.2) (x, v) := by
    have hfst : ContinuousAt (fun q : S × E => q.1) (x, v) := continuousAt_fst
    have hsnd : ContinuousAt (fun q : S × E => q.2) (x, v) := continuousAt_snd
    have h1 : ContinuousAt (fun q : S × E => Bfun q.1) (x, v) :=
      ContinuousAt.comp (f := fun q : S × E => q.1) (x := (x, v)) (g := Bfun) hB_cont hfst
    have hp : ContinuousAt (fun q : S × E => (Bfun q.1, q.2)) (x, v) := h1.prodMk hsnd
    have hev : ContinuousAt (fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E => q.1 q.2 q.2)
        (Bfun x, v) := heval.continuousAt
    exact ContinuousAt.comp (f := fun q : S × E => (Bfun q.1, q.2)) (x := (x, v))
      (g := fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E => q.1 q.2 q.2) hev hp
  have hD_joint (v : E) : ContinuousAt (fun q : S × E => Dfun q.1 q.2 q.2) (x, v) := by
    have hfst : ContinuousAt (fun q : S × E => q.1) (x, v) := continuousAt_fst
    have hsnd : ContinuousAt (fun q : S × E => q.2) (x, v) := continuousAt_snd
    have h1 : ContinuousAt (fun q : S × E => Dfun q.1) (x, v) :=
      ContinuousAt.comp (f := fun q : S × E => q.1) (x := (x, v)) (g := Dfun) hD_cont hfst
    have hp : ContinuousAt (fun q : S × E => (Dfun q.1, q.2)) (x, v) := h1.prodMk hsnd
    have hev : ContinuousAt (fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E => q.1 q.2 q.2)
        (Dfun x, v) := heval.continuousAt
    exact ContinuousAt.comp (f := fun q : S × E => (Dfun q.1, q.2)) (x := (x, v))
      (g := fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E => q.1 q.2 q.2) hev hp
  have hR_joint (v : E) : ContinuousAt (fun q : S × E => Rfun q.1 q.2 q.2) (x, v) := by
    have hfst : ContinuousAt (fun q : S × E => q.1) (x, v) := continuousAt_fst
    have hsnd : ContinuousAt (fun q : S × E => q.2) (x, v) := continuousAt_snd
    have h1 : ContinuousAt (fun q : S × E => Rfun q.1) (x, v) :=
      ContinuousAt.comp (f := fun q : S × E => q.1) (x := (x, v)) (g := Rfun) hR_cont hfst
    have hp : ContinuousAt (fun q : S × E => (Rfun q.1, q.2)) (x, v) := h1.prodMk hsnd
    have hev : ContinuousAt (fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E => q.1 q.2 q.2)
        (Rfun x, v) := heval.continuousAt
    exact ContinuousAt.comp (f := fun q : S × E => (Rfun q.1, q.2)) (x := (x, v))
      (g := fun q : (E →L[ℝ] E →L[ℝ] ℝ) × E => q.1 q.2 q.2) hev hp
  have hHx : ∀ v : E, ‖v‖ = 1 →
      |Bfun x v v - Dfun x v v| - (ε / 2) * Rfun x v v < 0 := by
    intro v hv
    have hvne : v ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv
      norm_num at hv
    have hBx := bilinearForm_frame_apply x x hxbase (b x) v v
    have hDx := bilinearForm_frame_apply x x hxbase (d x) v v
    have hRx := bilinearForm_frame_apply x x hxbase (ρ.inner x) v v
    have hsub : Bfun x v v - Dfun x v v = 0 := by
      dsimp [Bfun, Dfun, frameBilinear]
      rw [hBx, hDx]
      exact sub_eq_zero.2 (hx (e.symm x v))
    have hRpos : 0 < Rfun x v v := by
      dsimp [Rfun, frameBilinear]
      change 0 < ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) (fun z : S ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x) ⟨x, ρ.inner x⟩).2 v v
      rw [hRx]
      have hne : e.symm x v ≠ 0 := by
        intro h0
        exact hvne (((e.continuousLinearEquivAt ℝ x hxbase).symm.map_eq_zero_iff (x := v)).1 h0)
      exact ρ.pos x (e.symm x v) hne
    rw [hsub, abs_zero, zero_sub]
    exact neg_lt_zero.mpr (mul_pos (by positivity) hRpos)
  have hsel : ∀ v : Metric.sphere (0 : E) 1,
      ∃ U : Set S, U ∈ 𝓝 x ∧ ∃ V : Set E, V ∈ 𝓝 (v : E) ∧
        ∀ y ∈ U, ∀ w ∈ V, localComparison Bfun Dfun Rfun (ε / 2) (y, w) < 0 := by
    intro v
    have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    have hHcont : ContinuousAt (localComparison Bfun Dfun Rfun (ε / 2)) (x, (v : E)) := by
      have hB := hB_joint (v : E)
      have hD := hD_joint (v : E)
      have hR := hR_joint (v : E)
      exact ((hB.sub hD).abs).sub (continuousAt_const.mul hR)
    have hlt : localComparison Bfun Dfun Rfun (ε / 2) (x, (v : E)) < 0 := by
      simpa only [localComparison] using hHx (v : E) hv
    have hev : ∀ᶠ q : S × E in 𝓝 (x, (v : E)),
        localComparison Bfun Dfun Rfun (ε / 2) q < 0 :=
      hHcont.tendsto.eventually_lt_const hlt
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hev
    refine ⟨U, hU, V, hV, ?_⟩
    intro y hy w hw
    exact hUV (Set.mem_prod.mpr ⟨hy, hw⟩)
  choose Uv hUv Vv hVv hHneg using hsel
  let W : Metric.sphere (0 : E) 1 → Set E := fun v => interior (Vv v)
  have hWopen : ∀ v, IsOpen (W v) := fun _ => isOpen_interior
  have hWcover : Metric.sphere (0 : E) 1 ⊆ ⋃ v, W v := by
    intro w hw
    exact Set.mem_iUnion.2 ⟨⟨w, hw⟩, mem_interior_iff_mem_nhds.mpr (hVv ⟨w, hw⟩)⟩
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover W hWopen hWcover
  let U : Set S := ⋂ v ∈ t, Uv v
  have hU_nhds : U ∈ 𝓝 x := by
    rw [show U = ⋂ v ∈ t, Uv v from rfl, Filter.biInter_finset_mem]
    exact fun v _ => hUv v
  have hUbase : U ∩ e.baseSet ∈ 𝓝 x := inter_mem hU_nhds (e.open_baseSet.mem_nhds hxbase)
  obtain ⟨O, hOsub, hOo, hxO⟩ := mem_nhds_iff.1 hUbase
  refine ⟨O, hOo, hxO, fun y hyO u ↦ ?_⟩
  have hyU : y ∈ U := (hOsub hyO).1
  have hybase : y ∈ e.baseSet := (hOsub hyO).2
  let v : E := (e ⟨y, u⟩).2
  have hv : e.symm y v = u := (e.continuousLinearEquivAt ℝ y hybase).symm_apply_apply u
  by_cases hv0 : v = 0
  · have hu0 : u = 0 := by
      rw [← hv, hv0]
      exact (e.continuousLinearEquivAt ℝ y hybase).symm.map_zero
    subst hu0
    simp
  · have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let z : E := ‖v‖⁻¹ • v
    have hznorm : ‖z‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvnorm.ne']
    have hzmem : z ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact hznorm
    have htz := ht hzmem
    rcases Set.mem_iUnion₂.1 htz with ⟨v0, hv0t, hzW⟩
    have hyUv0 : y ∈ Uv v0 := Set.mem_iInter₂.1 hyU v0 hv0t
    have hzV0 : z ∈ Vv v0 := interior_subset hzW
    have hHz : |Bfun y z z - Dfun y z z| - (ε / 2) * Rfun y z z < 0 := by
      simpa only [localComparison] using hHneg v0 y hyUv0 z hzV0
    have hzv : v = ‖v‖ • z := by
      dsimp [z]
      rw [smul_smul, mul_inv_cancel₀ hvnorm.ne', one_smul]
    have hBsc := eval_smul_smul (Bfun y) ‖v‖ z
    have hDsc := eval_smul_smul (Dfun y) ‖v‖ z
    have hRsc := eval_smul_smul (Rfun y) ‖v‖ z
    have hB' : Bfun y v v = ‖v‖ * ‖v‖ * Bfun y z z := by
      conv_lhs => rw [hzv]
      exact hBsc
    have hD' : Dfun y v v = ‖v‖ * ‖v‖ * Dfun y z z := by
      conv_lhs => rw [hzv]
      exact hDsc
    have hR' : Rfun y v v = ‖v‖ * ‖v‖ * Rfun y z z := by
      conv_lhs => rw [hzv]
      exact hRsc
    have hHzv : |Bfun y v v - Dfun y v v| - (ε / 2) * Rfun y v v =
        (‖v‖ * ‖v‖) * (|Bfun y z z - Dfun y z z| - (ε / 2) * Rfun y z z) := by
      rw [hB', hD', hR']
      rw [show (‖v‖ * ‖v‖ * Bfun y z z - ‖v‖ * ‖v‖ * Dfun y z z) =
        ‖v‖ * ‖v‖ * (Bfun y z z - Dfun y z z) by ring]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ * ‖v‖)]
      ring
    have hHv : |Bfun y v v - Dfun y v v| - (ε / 2) * Rfun y v v < 0 := by
      rw [hHzv]
      exact mul_neg_of_pos_of_neg (mul_pos hvnorm hvnorm) hHz
    have hFframe := bilinearForm_frame_apply x y hybase (b y) v v
    have hDframe := bilinearForm_frame_apply x y hybase (d y) v v
    have hRframe := bilinearForm_frame_apply x y hybase (ρ.inner y) v v
    have hFval : Bfun y v v - Dfun y v v = b y u u - d y u u := by
      dsimp [Bfun, Dfun, frameBilinear]
      rw [hFframe, hDframe, hv]
    have hRval : Rfun y v v = ρ.inner y u u := by
      dsimp [Rfun, frameBilinear]
      rw [hRframe, hv]
    rw [hFval, hRval] at hHv
    exact le_of_lt (sub_neg.mp hHv)

end LocalDominance

end Kallenberg.Internal.StochasticGeometry.BracketOrder

namespace Kallenberg.Internal.StochasticGeometry.BracketOrder

section Plateaus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [T2Space S] [SecondCountableTopology S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m}

-- The countable cover and plateau construction require additional elaboration budget.
private lemma exists_countable_plateaus
    {M : ℝ≥0 → Ω → S} (ρ : SmoothRiemannianMetric I S) (b : SmoothBilinearForm I S)
    (h : ∀ x : S, ∃ d : SmoothBilinearForm I S,
      IsManifoldCovariation I 𝓕 P M d 0 ∧ ∀ u : TangentSpace I x, b x u u = d x u u)
    {ε : ℝ} (hε : 0 < ε) (x₀ : S) :
    ∃ (p : ℕ → C^∞⟮I, S; ℝ⟯) (d : ℕ → SmoothBilinearForm I S),
      (∀ i y, p i y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, ∀ y ∈ tsupport (p i), ∀ u : TangentSpace I y,
        |b y u u - d i y u u| ≤ (ε / 2) * ρ.inner y u u) ∧
      (∀ i, IsManifoldCovariation I 𝓕 P M (d i) 0) ∧
      (∀ y : S, ∃ i, y ∈ interior {z : S | p i z = 1}) := by
  classical
  choose d hd hdiag using h
  have hloc : ∀ x : S, ∃ U : Set S, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ u : TangentSpace I y,
        |b y u u - d x y u u| ≤ (ε / 2) * ρ.inner y u u :=
    fun x => exists_local_dominance ρ b (d x) (hdiag x) hε
  choose U hUo hxU hdom using hloc
  have hpick : ∀ x : S, ∃ p : C^∞⟮I, S; ℝ⟯, HasCompactSupport p ∧ tsupport p ⊆ U x ∧
      (∀ y, p y ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ᶠ y in 𝓝 x, p y = 1 := by
    intro x
    obtain ⟨p, hpc, hps, hp01, hp1⟩ := SmoothCutoff.cutoff I (isCompact_singleton (x := x)) (hUo x)
      (Set.singleton_subset_iff.2 (hxU x))
    refine ⟨p, hpc, hps, hp01, ?_⟩
    simpa only [nhdsSet_singleton] using hp1
  choose p hpc hps hp01 hp1 using hpick
  let W : S → Set S := fun x => interior {y : S | p x y = 1}
  have hWopen : ∀ x, IsOpen (W x) := fun _ => isOpen_interior
  have hWmem : ∀ x, x ∈ W x := by
    intro x
    exact mem_interior_iff_mem_nhds.mpr (by exact hp1 x)
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W hWopen
  have hTcover : ∀ y : S, ∃ x ∈ T, y ∈ W x := by
    intro y
    have hy : y ∈ ⋃ x ∈ T, W x := by
      rw [hTU]
      exact Set.mem_iUnion.2 ⟨y, hWmem y⟩
    rcases Set.mem_iUnion₂.1 hy with ⟨x, hxT, hyW⟩
    exact ⟨x, hxT, hyW⟩
  have hTne : T.Nonempty := by
    obtain ⟨x, hxT, -⟩ := hTcover x₀
    exact ⟨x, hxT⟩
  obtain ⟨u, hu⟩ := hTc.exists_eq_range hTne
  let pseq : ℕ → C^∞⟮I, S; ℝ⟯ := fun n => p (u n)
  let dseq : ℕ → SmoothBilinearForm I S := fun n => d (u n)
  refine ⟨pseq, dseq, ?_, ?_, ?_, ?_⟩
  · intro n y
    exact hp01 (u n) y
  · intro n y hy v
    exact hdom (u n) y (hps (u n) hy) v
  · intro n
    exact hd (u n)
  · intro y
    obtain ⟨x, hxT, hyW⟩ := hTcover y
    have hxrange : x ∈ Set.range u := by simpa only [hu] using hxT
    obtain ⟨n, hn⟩ := hxrange
    subst hn
    exact ⟨n, hyW⟩

end Plateaus

end Kallenberg.Internal.StochasticGeometry.BracketOrder

namespace Kallenberg.Internal.StochasticGeometry.BracketOrder

section AlgebraHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

private lemma sum_mulTwo {ι : Type*} (s : Finset ι) (f : ι → C^∞⟮I, S; ℝ⟯) (A : SmoothBilinearForm I S) :
    (∑ i ∈ s, FormBundles.mulTwo (f i) A) = FormBundles.mulTwo (∑ i ∈ s, f i) A := by
  ext y : 1
  ext u v
  have h1 : (∑ i ∈ s, FormBundles.mulTwo (f i) A) y =
      ∑ i ∈ s, (FormBundles.mulTwo (f i) A) y := by
    rw [← ContMDiffSection.coeAddHom_apply (I := I) (F := E →L[ℝ] E →L[ℝ] ℝ) (n := ∞)
      (V := fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)]
    rw [map_sum]
    simp only [ContMDiffSection.coeAddHom_apply, Finset.sum_apply]
  have h2 : (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
    have h := map_sum (ContMDiffMap.coeFnAddMonoidHom (I := I) (N := S) (I' := 𝓘(ℝ, ℝ))
      (G := ℝ) (n := ∞)) f s
    have h' : ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, (f i : S → ℝ) := by
      change (ContMDiffMap.coeFnAddMonoidHom (∑ i ∈ s, f i) : S → ℝ) =
        ∑ i ∈ s, (ContMDiffMap.coeFnAddMonoidHom (f i) : S → ℝ)
      exact h
    exact (congrFun h' y).trans (Finset.sum_apply _ _ _)
  rw [h1]
  rw [sum_apply, sum_apply]
  simp only [FormBundles.mulTwo_apply, smul_apply, smul_eq_mul]
  rw [h2, Finset.sum_mul]

private lemma mulTwo_sub (f : C^∞⟮I, S; ℝ⟯) (A B : SmoothBilinearForm I S) :
    FormBundles.mulTwo f (A - B) = FormBundles.mulTwo f A - FormBundles.mulTwo f B := by
  ext y : 1
  ext u v
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply, FormBundles.mulTwo_apply,
    smul_apply, smul_eq_mul, mul_sub]

private lemma mulTwo_add (f : C^∞⟮I, S; ℝ⟯) (A B : SmoothBilinearForm I S) :
    FormBundles.mulTwo f (A + B) = FormBundles.mulTwo f A + FormBundles.mulTwo f B := by
  ext y : 1
  ext u v
  simp only [ContMDiffSection.coe_add, Pi.add_apply, add_apply, FormBundles.mulTwo_apply,
    smul_apply, smul_eq_mul, mul_add]

private lemma sum_mul_prod_compl (a : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, a i * ∏ j ∈ Finset.range i, (1 - a j) =
      1 - ∏ j ∈ Finset.range N, (1 - a j) := by
  rw [Finset.prod_one_sub_ordered, sub_sub_cancel]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 1
  refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
  ext j
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  constructor
  · intro hji
    exact ⟨lt_trans hji (Finset.mem_range.1 hi), hji⟩
  · rintro ⟨hjN, hji⟩
    exact hji

omit [IsManifold I ∞ S] in
private lemma w_apply (p : ℕ → C^∞⟮I, S; ℝ⟯) (i : ℕ) (y : S) :
    (p i * ∏ j ∈ Finset.range i, (1 - p j)) y =
      p i y * ∏ j ∈ Finset.range i, (1 - p j y) := by
  change (ContMDiffMap.evalRingHom (I := I) (I' := 𝓘(ℝ, ℝ)) (N := S) (R := ℝ) (n := ∞) y)
    (p i * ∏ j ∈ Finset.range i, (1 - p j)) = _
  rw [map_mul, map_prod]
  rfl

end AlgebraHelpers

end Kallenberg.Internal.StochasticGeometry.BracketOrder

namespace Kallenberg.Internal.StochasticGeometry.BracketOrder

section Bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
  [T2Space S] [SecondCountableTopology S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

-- The finite-prefix sum and path-integral identities require additional elaboration budget.
private lemma bound_of_epsilon
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → S} (hM : IsManifoldSemimartingale I 𝓕 P M)
    (ρ : SmoothRiemannianMetric I S) (ρf : SmoothBilinearForm I S)
    (hρf : ∀ (y : S) (u : TangentSpace I y), ρf y u u = ρ.inner y u u)
    (b : SmoothBilinearForm I S)
    (h : ∀ x : S, ∃ d : SmoothBilinearForm I S,
      IsManifoldCovariation I 𝓕 P M d 0 ∧ ∀ u : TangentSpace I x, b x u u = d x u u)
    (B : SmoothBilinearForm I S →ₗ[ℝ] (ℝ≥0 → Ω → ℝ))
    (hBcov : ∀ c : SmoothBilinearForm I S, IsManifoldCovariation I 𝓕 P M c (B c))
    (hBscalar : ∀ᵐ ω ∂P, ∀ (f : C^∞⟮I, S; ℝ⟯) (c c' : SmoothBilinearForm I S),
      (∀ x, c' x = f x • c x) → ∀ t, B c' t ω =
        finiteVariationIntegral (fun s _ => f (M s ω)) (B c) t ω)
    (hBmono : ∀ᵐ ω ∂P, ∀ c : SmoothBilinearForm I S,
      (∀ (x : S) (u : TangentSpace I x), 0 ≤ c x u u) → Monotone fun t => B c t ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |B b t ω| ≤ ε * B ρf t ω := by
  classical
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  let x₀ : S := M 0 ω₀
  obtain ⟨p, d, hp01, hdom, hd, hcover⟩ :=
    exists_countable_plateaus (I := I) (S := S) (P := P) (𝓕 := 𝓕) (M := M) ρ b h hε x₀
  let Aplus : SmoothBilinearForm I S := ε • ρf + b
  let Aminus : SmoothBilinearForm I S := ε • ρf - b
  let w : ℕ → C^∞⟮I, S; ℝ⟯ := fun i => p i * ∏ j ∈ Finset.range i, (1 - p j)
  let φplus : ℕ → SmoothBilinearForm I S := fun i => FormBundles.mulTwo (w i) (Aplus - d i)
  let φminus : ℕ → SmoothBilinearForm I S := fun i => FormBundles.mulTwo (w i) (Aminus + d i)
  have hw_apply' : ∀ i y, w i y = p i y * ∏ j ∈ Finset.range i, (1 - p j y) := by
    intro i y
    exact w_apply p i y
  have hw_nonneg (i : ℕ) (y : S) : 0 ≤ w i y := by
    rw [hw_apply' i y]
    have hpi := (hp01 i y).1
    have hprod : 0 ≤ ∏ j ∈ Finset.range i, (1 - p j y) := by
      refine Finset.prod_nonneg fun j _ => ?_
      have hj := hp01 j y
      linarith [hj.1, hj.2]
    exact mul_nonneg hpi hprod
  have hw_supp (i : ℕ) : tsupport (w i) ⊆ tsupport (p i) := by
    refine closure_mono ?_
    intro y hy
    change w i y ≠ 0 at hy
    change p i y ≠ 0
    intro hpi0
    rw [hw_apply' i y, hpi0, zero_mul] at hy
    exact hy rfl
  have hφplus_nonneg (i : ℕ) : ∀ y u, 0 ≤ (φplus i) y u u := by
    intro y u
    by_cases hw0 : w i y = 0
    · simp only [φplus, FormBundles.mulTwo_apply, smul_apply, smul_eq_mul, hw0, zero_mul]
      exact le_rfl
    · have hysupp : y ∈ tsupport (p i) :=
        hw_supp i (subset_closure (show y ∈ Function.support (w i) from hw0))
      have hdom_i := hdom i y hysupp u
      have hR_nonneg : 0 ≤ ρ.inner y u u := by
        by_cases hu : u = 0
        · simp [hu]
        · exact le_of_lt (ρ.pos y u hu)
      have hbminus_ge : -((ε / 2) * ρ.inner y u u) ≤ b y u u - d i y u u := (abs_le.mp hdom_i).1
      have hA_nonneg : 0 ≤ (Aplus - d i) y u u := by
        have h1 : (Aplus - d i) y u u = ε * ρf y u u + b y u u - d i y u u := by
          simp only [Aplus, ContMDiffSection.coe_sub, ContMDiffSection.coe_add,
            ContMDiffSection.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
            sub_apply, add_apply, smul_apply, smul_eq_mul]
        have hval : (Aplus - d i) y u u = ε * ρ.inner y u u + b y u u - d i y u u := by
          rw [h1, hρf y u]
        rw [hval]
        nlinarith [hR_nonneg, hbminus_ge, hε]
      have hvalφ : (φplus i) y u u = w i y * ((Aplus - d i) y u u) := by
        simp only [φplus, FormBundles.mulTwo_apply, smul_apply, smul_eq_mul]
      rw [hvalφ]
      exact mul_nonneg (hw_nonneg i y) hA_nonneg
  have hφminus_nonneg (i : ℕ) : ∀ y u, 0 ≤ (φminus i) y u u := by
    intro y u
    by_cases hw0 : w i y = 0
    · simp only [φminus, FormBundles.mulTwo_apply, smul_apply, smul_eq_mul, hw0, zero_mul]
      exact le_rfl
    · have hysupp : y ∈ tsupport (p i) :=
        hw_supp i (subset_closure (show y ∈ Function.support (w i) from hw0))
      have hdom_i := hdom i y hysupp u
      have hR_nonneg : 0 ≤ ρ.inner y u u := by
        by_cases hu : u = 0
        · simp [hu]
        · exact le_of_lt (ρ.pos y u hu)
      have hbminus_le : b y u u - d i y u u ≤ (ε / 2) * ρ.inner y u u := (abs_le.mp hdom_i).2
      have hA_nonneg : 0 ≤ (Aminus + d i) y u u := by
        have h1 : (Aminus + d i) y u u = ε * ρf y u u - b y u u + d i y u u := by
          simp only [Aminus, ContMDiffSection.coe_add, ContMDiffSection.coe_sub,
            ContMDiffSection.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
            add_apply, sub_apply, smul_apply, smul_eq_mul]
        have hval : (Aminus + d i) y u u = ε * ρ.inner y u u - b y u u + d i y u u := by
          rw [h1, hρf y u]
        rw [hval]
        nlinarith [hR_nonneg, hbminus_le, hε]
      have hvalφ : (φminus i) y u u = w i y * ((Aminus + d i) y u u) := by
        simp only [φminus, FormBundles.mulTwo_apply, smul_apply, smul_eq_mul]
      rw [hvalφ]
      exact mul_nonneg (hw_nonneg i y) hA_nonneg
  have hBd_zero : ∀ i, Indistinguishable P (B (d i)) (0 : ℝ≥0 → Ω → ℝ) := by
    intro i
    obtain ⟨-, huniq⟩ := exists_isManifoldCovariation_and_unique h𝓕 hM (d i)
    exact ((huniq (0 : ℝ≥0 → Ω → ℝ) (B (d i)) (hd i)).1 (hBcov (d i))).2
  have hBwd_ae : ∀ᵐ ω ∂P, ∀ i t, B (FormBundles.mulTwo (w i) (d i)) t ω = 0 := by
    rw [ae_all_iff]
    intro i
    filter_upwards [hBd_zero i, hBscalar] with ω hdiω hscalar t
    rw [hscalar (w i) (d i) (FormBundles.mulTwo (w i) (d i)) (fun _ => rfl) t]
    have hdiω' : ∀ s : ℝ≥0, B (d i) s ω = 0 := fun s => by simpa using hdiω s
    simp only [finiteVariationIntegral]
    rw [show (fun s : ℝ≥0 => B (d i) s ω) = fun _ => (0 : ℝ) from funext hdiω']
    simp [pathIntegral, pathVariation_const, pathMeasure_const]
  have hplus_ae : ∀ᵐ ω ∂P, ∀ i t, 0 ≤ B (φplus i) t ω := by
    rw [ae_all_iff]
    intro i
    filter_upwards [hBmono, (hBcov (φplus i)).zero] with ω hmono hzero t
    have hmt : B (φplus i) 0 ω ≤ B (φplus i) t ω :=
      hmono (φplus i) (hφplus_nonneg i) (zero_le : (0 : ℝ≥0) ≤ t)
    linarith
  have hminus_ae : ∀ᵐ ω ∂P, ∀ i t, 0 ≤ B (φminus i) t ω := by
    rw [ae_all_iff]
    intro i
    filter_upwards [hBmono, (hBcov (φminus i)).zero] with ω hmono hzero t
    have hmt : B (φminus i) 0 ω ≤ B (φminus i) t ω :=
      hmono (φminus i) (hφminus_nonneg i) (zero_le : (0 : ℝ≥0) ≤ t)
    linarith
  have hplus_w_ae : ∀ᵐ ω ∂P, ∀ i t, 0 ≤ B (FormBundles.mulTwo (w i) Aplus) t ω := by
    filter_upwards [hplus_ae, hBwd_ae] with ω hplus hwd i t
    have hφ := hplus i t
    have hzero := hwd i t
    have hform : φplus i = FormBundles.mulTwo (w i) Aplus - FormBundles.mulTwo (w i) (d i) := by
      dsimp [φplus]
      exact mulTwo_sub (w i) Aplus (d i)
    have hrel : B (φplus i) t ω =
        B (FormBundles.mulTwo (w i) Aplus) t ω - B (FormBundles.mulTwo (w i) (d i)) t ω := by
      have hsub : B (FormBundles.mulTwo (w i) Aplus - FormBundles.mulTwo (w i) (d i)) =
          B (FormBundles.mulTwo (w i) Aplus) - B (FormBundles.mulTwo (w i) (d i)) :=
        map_sub B _ _
      rw [hform]
      have h' : B (FormBundles.mulTwo (w i) Aplus - FormBundles.mulTwo (w i) (d i)) t ω =
          (B (FormBundles.mulTwo (w i) Aplus) - B (FormBundles.mulTwo (w i) (d i))) t ω :=
        congrFun (congrFun hsub t) ω
      simpa only [Pi.sub_apply] using h'
    rw [hrel, hzero, sub_zero] at hφ
    exact hφ
  have hminus_w_ae : ∀ᵐ ω ∂P, ∀ i t, 0 ≤ B (FormBundles.mulTwo (w i) Aminus) t ω := by
    filter_upwards [hminus_ae, hBwd_ae] with ω hminus hwd i t
    have hφ := hminus i t
    have hzero := hwd i t
    have hform : φminus i = FormBundles.mulTwo (w i) Aminus + FormBundles.mulTwo (w i) (d i) := by
      dsimp [φminus]
      exact mulTwo_add (w i) Aminus (d i)
    have hrel : B (φminus i) t ω =
        B (FormBundles.mulTwo (w i) Aminus) t ω + B (FormBundles.mulTwo (w i) (d i)) t ω := by
      have hadd : B (FormBundles.mulTwo (w i) Aminus + FormBundles.mulTwo (w i) (d i)) =
          B (FormBundles.mulTwo (w i) Aminus) + B (FormBundles.mulTwo (w i) (d i)) :=
        map_add B _ _
      rw [hform]
      have h' : B (FormBundles.mulTwo (w i) Aminus + FormBundles.mulTwo (w i) (d i)) t ω =
          (B (FormBundles.mulTwo (w i) Aminus) + B (FormBundles.mulTwo (w i) (d i))) t ω :=
        congrFun (congrFun hadd t) ω
      simpa only [Pi.add_apply] using h'
    rw [hrel, hzero, add_zero] at hφ
    exact hφ
  filter_upwards [hM.continuous, hBscalar, hplus_w_ae, hminus_w_ae,
    (hBcov Aplus).continuous, (hBcov Aplus).zero, (hBcov Aplus).hasLocallyFiniteVariation,
    (hBcov Aminus).continuous, (hBcov Aminus).zero, (hBcov Aminus).hasLocallyFiniteVariation]
    with ω hMc hscalar hplusw hminusw hApc hAp0 hApv hAmc hAm0 hAmv t
  let K : Set S := (fun s : ℝ≥0 => M s ω) '' Set.Icc 0 t
  have hKcompact : IsCompact K := isCompact_Icc.image hMc
  have hcoverK : K ⊆ ⋃ i, interior {z : S | p i z = 1} := by
    intro y hy
    rcases hy with ⟨s, -, rfl⟩
    obtain ⟨i, hi⟩ := hcover (M s ω)
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨sfin, hsfin⟩ := hKcompact.elim_finite_subcover
    (fun i : ℕ => interior {z : S | p i z = 1}) (fun _ => isOpen_interior) hcoverK
  let N : ℕ := sfin.sup id + 1
  have hsum_one : ∀ s ∈ Set.Icc (0 : ℝ≥0) t, ∑ i ∈ Finset.range N, w i (M s ω) = 1 := by
    intro s hs
    have hmem : M s ω ∈ K := ⟨s, hs, rfl⟩
    have hcov := hsfin hmem
    rcases Set.mem_iUnion₂.1 hcov with ⟨i, hi_s, hiW⟩
    have hpi1 : p i (M s ω) = 1 := by
      have hmem' : M s ω ∈ ({z : S | p i z = 1} : Set S) := interior_subset hiW
      exact hmem'
    have hiN : i < N := by
      have hile : i ≤ sfin.sup id := Finset.le_sup (f := id) hi_s
      exact Nat.lt_succ_of_le hile
    have hprod_zero : (∏ j ∈ Finset.range N, (1 - p j (M s ω))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hiN) ?_
      simp only [hpi1, sub_self]
    have htel := sum_mul_prod_compl (fun j => p j (M s ω)) N
    have hlist : ∑ i ∈ Finset.range N, w i (M s ω) =
        ∑ i ∈ Finset.range N, p i (M s ω) * ∏ j ∈ Finset.range i, (1 - p j (M s ω)) := by
      refine Finset.sum_congr rfl fun i _ => hw_apply' i (M s ω)
    rw [hlist, htel, hprod_zero, sub_zero]
  let wSum : C^∞⟮I, S; ℝ⟯ := ∑ i ∈ Finset.range N, w i
  have hwSum_apply : ∀ s, wSum (M s ω) = ∑ i ∈ Finset.range N, w i (M s ω) :=
    fun s => BracketVersions.prefix_apply w N (M s ω)
  have hsum_plus : 0 ≤ B Aplus t ω := by
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range N,
        B (FormBundles.mulTwo (w i) Aplus) t ω :=
      Finset.sum_nonneg fun i _ => hplusw i t
    have hBmap : B (∑ i ∈ Finset.range N, FormBundles.mulTwo (w i) Aplus) t ω =
        ∑ i ∈ Finset.range N, B (FormBundles.mulTwo (w i) Aplus) t ω := by
      have h := congrArg (fun F : ℝ≥0 → Ω → ℝ => F t ω)
        (map_sum B (fun i => FormBundles.mulTwo (w i) Aplus) (Finset.range N))
      simpa only [Finset.sum_apply] using h
    have hform : (∑ i ∈ Finset.range N, FormBundles.mulTwo (w i) Aplus) =
        FormBundles.mulTwo wSum Aplus := by
      dsimp [wSum]
      exact sum_mulTwo (Finset.range N) w Aplus
    have hscalar := hscalar wSum Aplus (FormBundles.mulTwo wSum Aplus) (fun _ => rfl) t
    have hpath : finiteVariationIntegral (fun s _ => wSum (M s ω)) (B Aplus) t ω =
        finiteVariationIntegral (fun _ _ => (1 : ℝ)) (B Aplus) t ω := by
      simp only [finiteVariationIntegral]
      refine pathIntegral_congr (fun s => B Aplus s ω) fun s hs0 hst => ?_
      rw [hwSum_apply s, hsum_one s ⟨le_of_lt hs0, hst⟩]
    have hspec : finiteVariationIntegral (fun _ _ => (1 : ℝ)) (B Aplus) t ω = B Aplus t ω := by
      simp only [finiteVariationIntegral]
      rw [(pathIntegral_spec hApv hApc.isRightContinuous).2.1 t, hAp0, sub_zero]
    calc
      0 ≤ ∑ i ∈ Finset.range N, B (FormBundles.mulTwo (w i) Aplus) t ω := hsum_nonneg
      _ = B (∑ i ∈ Finset.range N, FormBundles.mulTwo (w i) Aplus) t ω := hBmap.symm
      _ = B (FormBundles.mulTwo wSum Aplus) t ω := by rw [hform]
      _ = finiteVariationIntegral (fun s _ => wSum (M s ω)) (B Aplus) t ω := hscalar
      _ = finiteVariationIntegral (fun _ _ => (1 : ℝ)) (B Aplus) t ω := hpath
      _ = B Aplus t ω := hspec
  have hsum_minus : 0 ≤ B Aminus t ω := by
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range N,
        B (FormBundles.mulTwo (w i) Aminus) t ω :=
      Finset.sum_nonneg fun i _ => hminusw i t
    have hBmap : B (∑ i ∈ Finset.range N, FormBundles.mulTwo (w i) Aminus) t ω =
        ∑ i ∈ Finset.range N, B (FormBundles.mulTwo (w i) Aminus) t ω := by
      have h := congrArg (fun F : ℝ≥0 → Ω → ℝ => F t ω)
        (map_sum B (fun i => FormBundles.mulTwo (w i) Aminus) (Finset.range N))
      simpa only [Finset.sum_apply] using h
    have hform : (∑ i ∈ Finset.range N, FormBundles.mulTwo (w i) Aminus) =
        FormBundles.mulTwo wSum Aminus := by
      dsimp [wSum]
      exact sum_mulTwo (Finset.range N) w Aminus
    have hscalar := hscalar wSum Aminus (FormBundles.mulTwo wSum Aminus) (fun _ => rfl) t
    have hpath : finiteVariationIntegral (fun s _ => wSum (M s ω)) (B Aminus) t ω =
        finiteVariationIntegral (fun _ _ => (1 : ℝ)) (B Aminus) t ω := by
      simp only [finiteVariationIntegral]
      refine pathIntegral_congr (fun s => B Aminus s ω) fun s hs0 hst => ?_
      rw [hwSum_apply s, hsum_one s ⟨le_of_lt hs0, hst⟩]
    have hspec : finiteVariationIntegral (fun _ _ => (1 : ℝ)) (B Aminus) t ω = B Aminus t ω := by
      simp only [finiteVariationIntegral]
      rw [(pathIntegral_spec hAmv hAmc.isRightContinuous).2.1 t, hAm0, sub_zero]
    calc
      0 ≤ ∑ i ∈ Finset.range N, B (FormBundles.mulTwo (w i) Aminus) t ω := hsum_nonneg
      _ = B (∑ i ∈ Finset.range N, FormBundles.mulTwo (w i) Aminus) t ω := hBmap.symm
      _ = B (FormBundles.mulTwo wSum Aminus) t ω := by rw [hform]
      _ = finiteVariationIntegral (fun s _ => wSum (M s ω)) (B Aminus) t ω := hscalar
      _ = finiteVariationIntegral (fun _ _ => (1 : ℝ)) (B Aminus) t ω := hpath
      _ = B Aminus t ω := hspec
  have hBAplus : B Aplus t ω = ε * B ρf t ω + B b t ω := by
    have h := congrArg (fun F : ℝ≥0 → Ω → ℝ => F t ω)
      (show B Aplus = ε • B ρf + B b by
        dsimp [Aplus]
        rw [map_add, map_smul])
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h
  have hBAminus : B Aminus t ω = ε * B ρf t ω - B b t ω := by
    have h := congrArg (fun F : ℝ≥0 → Ω → ℝ => F t ω)
      (show B Aminus = ε • B ρf - B b by
        dsimp [Aminus]
        rw [map_sub B, map_smul B])
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h
  rw [abs_le]
  constructor <;> linarith

end Bound

end Kallenberg.Internal.StochasticGeometry.BracketOrder

namespace Kallenberg.Internal.StochasticGeometry.BracketOrder

section Target

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S]
  [T2Space S] [SecondCountableTopology S]
  {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
  [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

private lemma eq_zero_of_abs_le_div_mul {a c : ℝ}
    (h : ∀ n : ℕ, |a| ≤ (1 / ((n : ℝ) + 1)) * c) : a = 0 := by
  have h0 : |a| ≤ c := by simpa using h 0
  by_contra ha
  have hpos : 0 < |a| := abs_pos.mpr ha
  have hcpos : 0 < c := lt_of_lt_of_le hpos h0
  obtain ⟨N, hN⟩ := exists_nat_gt (c / |a|)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : c / |a| < (N : ℝ) + 1 := lt_trans hN (by linarith)
  have h2 : c < |a| * ((N : ℝ) + 1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hpos).1 h1
  have h3 : (1 / ((N : ℝ) + 1)) * c < |a| := by
    rw [show (1 / ((N : ℝ) + 1)) * c = c / ((N : ℝ) + 1) by ring]
    exact (div_lt_iff₀ hNpos).2 h2
  exact (not_lt_of_ge (h N)) h3

/-- Local comparison by positive forms: if every point has a smooth bilinear form whose quadratic
form agrees with that of `b` and whose covariation vanishes, then the covariation of `b` vanishes.
-/
theorem vanish (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → S} (hM : IsManifoldSemimartingale I 𝓕 P M)
    (ρ : SmoothRiemannianMetric I S) (b : SmoothBilinearForm I S)
    (h : ∀ x : S, ∃ d : SmoothBilinearForm I S,
      IsManifoldCovariation I 𝓕 P M d 0 ∧ ∀ u : TangentSpace I x, b x u u = d x u u) :
    IsManifoldCovariation I 𝓕 P M b 0 := by
  classical
  obtain ⟨B, hBcov, hBae⟩ := exists_linearMap_isManifoldCovariation h𝓕 hM
  have hBscalar : ∀ᵐ ω ∂P, ∀ (f : C^∞⟮I, S; ℝ⟯) (c c' : SmoothBilinearForm I S),
      (∀ x, c' x = f x • c x) → ∀ t, B c' t ω =
        finiteVariationIntegral (fun s _ => f (M s ω)) (B c) t ω :=
    hBae.mono fun ω hω => hω.1
  have hBmono : ∀ᵐ ω ∂P, ∀ c : SmoothBilinearForm I S,
      (∀ (x : S) (u : TangentSpace I x), 0 ≤ c x u u) → Monotone fun t => B c t ω :=
    hBae.mono fun ω hω => hω.2
  let ρf : SmoothBilinearForm I S := ⟨ρ.inner, ρ.contMDiff⟩
  have hρf : ∀ (y : S) (u : TangentSpace I y), ρf y u u = ρ.inner y u u := fun _ _ => rfl
  have hbound : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      |B b t ω| ≤ (1 / ((n : ℝ) + 1)) * B ρf t ω := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact bound_of_epsilon h𝓕 hM ρ ρf hρf b h B hBcov hBscalar hBmono hε
  have hbound_all : ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℝ≥0),
      |B b t ω| ≤ (1 / ((n : ℝ) + 1)) * B ρf t ω := by
    rw [ae_all_iff]
    intro n
    exact hbound n
  have hzero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B b t ω = 0 := by
    filter_upwards [hbound_all] with ω hω t
    exact eq_zero_of_abs_le_div_mul (fun n => hω n t)
  have hind : Indistinguishable P (fun _ _ => (0 : ℝ)) (B b) := by
    filter_upwards [hzero] with ω hω t
    exact (hω t).symm
  exact FiniteBracket.congr (hBcov b) (adapted_const 𝓕 (0 : ℝ)) hind

end Target

end Kallenberg.Internal.StochasticGeometry.BracketOrder
