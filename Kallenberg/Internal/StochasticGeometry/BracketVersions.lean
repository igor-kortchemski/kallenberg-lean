/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
-- opened for the private lemma `pathIntegral_congr_on_Icc`
import all Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.AtlasSeries
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Auxiliary results: Global versions and uniqueness

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Finite representations of the prefixes of an atlas series -/

section Prefix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The value of a finite sum of smooth functions, bundled as a smooth function, is the sum of the
values. -/
theorem BracketVersions.prefix_apply (p : ℕ → C^∞⟮I, S; ℝ⟯) (m : ℕ) (x : S) :
    (∑ r ∈ Finset.range m, p r) x = ∑ r ∈ Finset.range m, p r x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    rfl

variable [IsManifold I ∞ S]

/-- Representation of `(∑ r < m, p r) b` as a finite sum over the triples `(r, i, j)`, with the
explicit coefficients `p r b(∂_i, ∂_j)` in the coordinates `z r` and the differentials of the global
functions `F r i`. -/
theorem BracketVersions.prefixRep_triples {n : ℕ} {p : ℕ → C^∞⟮I, S; ℝ⟯} {z : ℕ → LocalCoordinates I S n}
    {F : ℕ → Fin n → C^∞⟮I, S; ℝ⟯} (hp : ∀ r, tsupport (p r) ⊆ (z r).source)
    (hF : ∀ r i, ∀ᶠ y in 𝓝ˢ (tsupport (p r)), F r i y = z r y i) (b : SmoothBilinearForm I S) (m : ℕ) :
    ∃ a : Fin m × Fin n × Fin n → C^∞⟮I, S; ℝ⟯,
      (∀ q x, a q x = p q.1 x * b x ((z q.1).coordVector q.2.1 x) ((z q.1).coordVector q.2.2 x)) ∧
      ∀ (x : S) (u v : TangentSpace I x), (∑ r ∈ Finset.range m, p r) x * b x u v =
        ∑ q, a q x * (mvfderiv I (F q.1 q.2.1) x u * mvfderiv I (F q.1 q.2.2) x v) := by
  choose a ha hsum using fun r ↦ AtlasSeries.bilinearForm_representation (z r) (F r) (p r) (hp r) (hF r) b
  refine ⟨fun q ↦ a q.1 q.2.1 q.2.2, fun q x ↦ ha _ _ _ x, fun x u v ↦ ?_⟩
  rw [BracketVersions.prefix_apply, Finset.sum_mul, Finset.sum_range, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hsum r x u v, Fintype.sum_prod_type]

/-- For every prefix `q = ∑ r < m, p r` of an atlas series, the form `q b` is a finite sum
`∑ i, a i (df i ⊗ dg i)` on the whole manifold, in the form in which `IsManifoldCovariation` uses
it. -/
theorem BracketVersions.prefixRep {n : ℕ} {p : ℕ → C^∞⟮I, S; ℝ⟯} {z : ℕ → LocalCoordinates I S n}
    {F : ℕ → Fin n → C^∞⟮I, S; ℝ⟯} (hp : ∀ r, tsupport (p r) ⊆ (z r).source)
    (hF : ∀ r i, ∀ᶠ y in 𝓝ˢ (tsupport (p r)), F r i y = z r y i) (b : SmoothBilinearForm I S) (m : ℕ) :
    ∃ (N : ℕ) (a f g : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u v : TangentSpace I x),
      (∑ r ∈ Finset.range m, p r) x * b x u v = ∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v) := by
  obtain ⟨a, -, hsum⟩ := BracketVersions.prefixRep_triples hp hF b m
  let e := Fintype.equivFin (Fin m × Fin n × Fin n)
  refine ⟨_, fun i ↦ a (e.symm i), fun i ↦ F (e.symm i).1 (e.symm i).2.1, fun i ↦ F (e.symm i).1 (e.symm i).2.2, fun x u v ↦ ?_⟩
  rw [hsum x u v]
  exact (e.symm.sum_comp fun q ↦ a q x * (mvfderiv I (F q.1 q.2.1) x u * mvfderiv I (F q.1 q.2.2) x v)).symm

variable [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- For every smooth bilinear form `b` there are smooth functions `q n`, eventually `1` on every
compact set, for which every form `q n b` is a finite sum `∑ i, a i (df i ⊗ dg i)` on the whole
manifold. -/
theorem BracketVersions.exists_plateaus [Nonempty S] (b : SmoothBilinearForm I S) :
    ∃ q : ℕ → C^∞⟮I, S; ℝ⟯, (∀ K : Set S, IsCompact K → ∃ M : ℕ, ∀ n ≥ M, ∀ x ∈ K, q n x = 1) ∧
      ∀ n, ∃ (N : ℕ) (a f g : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u v : TangentSpace I x),
        q n x * b x u v = ∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v) := by
  obtain ⟨p, z, F, -, hp, hF, hsum⟩ := AtlasSeries.atlas (I := I) (S := S)
  refine ⟨fun m ↦ ∑ r ∈ Finset.range m, p r, fun K hK ↦ ?_, BracketVersions.prefixRep (fun r ↦ (hp r).2) hF b⟩
  obtain ⟨M, hM⟩ := hsum K hK
  exact ⟨M, fun n hn x hx ↦ (BracketVersions.prefix_apply p n x).trans (hM n hn x hx)⟩

end Prefix

/-! ### Erasing a weight that is one -/

/-- The integral of a function that is `1` on `(0, t]` against a path that starts at `0` is the
value of the path at `t`. -/
private lemma pathIntegral_of_eq_one {x v : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ) (hc : Continuous x) (h0 : x 0 = 0)
    {t : ℝ≥0} (hv : ∀ s ≤ t, v s = 1) : pathIntegral v x t = x t := by
  rw [pathIntegral_congr x (w := fun _ ↦ 1) fun s _ hs ↦ hv s hs, (pathIntegral_spec hx hc.isRightContinuous).2.1, h0, sub_zero]

/-! ### Versions for forms with plateau representations -/

section Versions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The defining formula of a version of `b[X]`, for a finite sum over any finite index type,
possibly empty. -/
theorem BracketVersions.integral_eq {X : ℝ≥0 → Ω → S} {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {V : ℝ≥0 → Ω → ℝ} (hV : IsManifoldCovariation I 𝓕 P X b V) {κ : Type*} [Fintype κ] {k : C^∞⟮I, S; ℝ⟯}
    {a f g : κ → C^∞⟮I, S; ℝ⟯} {C : κ → ℝ≥0 → Ω → ℝ}
    (hk : ∀ (x : S) (u v : TangentSpace I x), k x * b x u v = ∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v))
    (hC : ∀ i, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f i (X t ω)) (fun t ω ↦ g i (X t ω)) (C i)) :
    Indistinguishable P (finiteVariationIntegral (fun t ω ↦ k (X t ω)) V)
      fun t ω ↦ ∑ i, finiteVariationIntegral (fun s ω ↦ a i (X s ω)) (C i) t ω := by
  let e := Fintype.equivFin κ
  have h := hV.integral_eq _ k (fun i ↦ a (e.symm i)) (fun i ↦ f (e.symm i)) (fun i ↦ g (e.symm i)) (fun i ↦ C (e.symm i))
    (fun x u v ↦ (hk x u v).trans
      (e.symm.sum_comp fun i ↦ a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v)).symm) fun i ↦ hC _
  filter_upwards [h] with ω hω t
  rw [hω t]
  exact e.symm.sum_comp fun i ↦ finiteVariationIntegral (fun s ω ↦ a i (X s ω)) (C i) t ω

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- Two versions `V` of `(q b)[X]` and `W` of `(r b)[X]` satisfy `r(X) · V = q(X) · W`, at all times
together outside one null set, if `q b` is a finite sum `∑ i, a i (df i ⊗ dg i)`. The form `r b`
needs no representation, and `b` need not be smooth. -/
theorem BracketVersions.comparePrefix (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {q r : C^∞⟮I, S; ℝ⟯} {κ : Type*} [Fintype κ]
    {a f g : κ → C^∞⟮I, S; ℝ⟯}
    (hq : ∀ (x : S) (u v : TangentSpace I x), q x * b x u v = ∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v))
    {V W : ℝ≥0 → Ω → ℝ} (hV : IsManifoldCovariation I 𝓕 P X (fun x ↦ q x • b x) V)
    (hW : IsManifoldCovariation I 𝓕 P X (fun x ↦ r x • b x) W) :
    Indistinguishable P (finiteVariationIntegral (fun t ω ↦ r (X t ω)) V) (finiteVariationIntegral (fun t ω ↦ q (X t ω)) W) := by
  have hX := hV.isManifoldSemimartingale
  choose C hC using fun i ↦ (exists_isSemimartingaleCovariation_and_unique h𝓕 (hX.isContinuousSemimartingale (f i))
    (hX.isContinuousSemimartingale (g i))).1
  have key : ∀ (x : S) (u v : TangentSpace I x), r x * (q x * b x u v) =
      ∑ i, (r * a i) x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v) := fun x u v ↦ by
    rw [hq x u v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
  have h1 := BracketVersions.integral_eq hV (k := r) (a := fun i ↦ r * a i) key hC
  have h2 := BracketVersions.integral_eq hW (k := q) (a := fun i ↦ r * a i)
    (fun x u v ↦ (mul_left_comm (q x) (r x) (b x u v)).trans (key x u v)) hC
  exact h1.trans h2.symm

/-- Uniqueness of the versions of `b[X]` for a family `b` of bilinear forms that need not be smooth:
it is enough that there are smooth functions `q n`, eventually `1` on every compact set, for which
every `q n b` is a finite sum `∑ i, a i (df i ⊗ dg i)`. -/
theorem BracketVersions.uniqueness (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {q : ℕ → C^∞⟮I, S; ℝ⟯}
    (hq1 : ∀ K : Set S, IsCompact K → ∃ M : ℕ, ∀ n ≥ M, ∀ x ∈ K, q n x = 1)
    (hq : ∀ n, ∃ (N : ℕ) (a f g : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u v : TangentSpace I x),
      q n x * b x u v = ∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v))
    {V V' : ℝ≥0 → Ω → ℝ} (hV : IsManifoldCovariation I 𝓕 P X b V) (hV' : IsManifoldCovariation I 𝓕 P X b V') :
    Indistinguishable P V V' := by
  have hX := hV.isManifoldSemimartingale
  have h : ∀ n, Indistinguishable P (finiteVariationIntegral (fun t ω ↦ q n (X t ω)) V)
      (finiteVariationIntegral (fun t ω ↦ q n (X t ω)) V') := by
    intro n
    obtain ⟨N, a, f, g, hrep⟩ := hq n
    choose C hC using fun i ↦ (exists_isSemimartingaleCovariation_and_unique h𝓕 (hX.isContinuousSemimartingale (f i))
      (hX.isContinuousSemimartingale (g i))).1
    exact (hV.integral_eq N _ a f g C hrep hC).trans (hV'.integral_eq N _ a f g C hrep hC).symm
  filter_upwards [hX.continuous, hV.continuous, hV.zero, hV.hasLocallyFiniteVariation, hV'.continuous, hV'.zero,
    hV'.hasLocallyFiniteVariation, ae_all_iff.2 h] with ω cX c1 z1 v1 c2 z2 v2 hω t
  obtain ⟨M, hM⟩ := hq1 ((fun s ↦ X s ω) '' Set.Icc 0 t) (isCompact_Icc.image cX)
  have h1 : ∀ s ≤ t, q M (X s ω) = 1 := fun s hs ↦ hM M le_rfl _ ⟨s, ⟨zero_le, hs⟩, rfl⟩
  exact (pathIntegral_of_eq_one v1 c1 z1 h1).symm.trans ((hω M t).trans (pathIntegral_of_eq_one v2 c2 z2 h1))

/-- Version criterion for a family `b` of bilinear forms with plateau representations, as in
`BracketVersions.uniqueness`: a process is a version of `b[X]` iff it is adapted and
indistinguishable from a given version. -/
theorem BracketVersions.version_iff (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {q : ℕ → C^∞⟮I, S; ℝ⟯}
    (hq1 : ∀ K : Set S, IsCompact K → ∃ M : ℕ, ∀ n ≥ M, ∀ x ∈ K, q n x = 1)
    (hq : ∀ n, ∃ (N : ℕ) (a f g : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u v : TangentSpace I x),
      q n x * b x u v = ∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v))
    {V V' : ℝ≥0 → Ω → ℝ} (hV : IsManifoldCovariation I 𝓕 P X b V) :
    IsManifoldCovariation I 𝓕 P X b V' ↔ Adapted 𝓕 V' ∧ Indistinguishable P V' V :=
  ⟨fun hV' ↦ ⟨hV'.adapted, BracketVersions.uniqueness h𝓕 hq1 hq hV' hV⟩, fun h ↦ FiniteBracket.congr hV h.1 h.2⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- Existence of a version of `b[X]` for a family `b` of bilinear forms with plateau
representations, as in `BracketVersions.uniqueness`. The versions for the forms `q n b` agree with
each other on every interval `[0, t]` for large `n`, and their upper limit is a version for `b`. -/
theorem BracketVersions.existence (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {q : ℕ → C^∞⟮I, S; ℝ⟯}
    (hq1 : ∀ K : Set S, IsCompact K → ∃ M : ℕ, ∀ n ≥ M, ∀ x ∈ K, q n x = 1)
    (hq : ∀ n, ∃ (N : ℕ) (a f g : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u v : TangentSpace I x),
      q n x * b x u v = ∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v)) :
    ∃ V : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P X b V := by
  choose N a f g hrep using hq
  have hex : ∀ n, ∃ V : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P X (fun x ↦ q n x • b x) V := by
    intro n
    choose C hC using fun i ↦ (exists_isSemimartingaleCovariation_and_unique h𝓕 (hX.isContinuousSemimartingale (f n i))
      (hX.isContinuousSemimartingale (g n i))).1
    exact ⟨_, FiniteBracket.isManifoldCovariation_sum h𝓕 hX (fun x u v ↦ hrep n x u v) hC⟩
  choose V hV using hex
  have hcomp : ∀ n k, _ := fun n k ↦ BracketVersions.comparePrefix h𝓕 (hrep n) (hV n) (hV k)
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ limsup (fun n ↦ V n t ω) atTop
  have hW : ∀ᵐ ω ∂P, ∀ t, ∃ n, (∀ s ≤ t, q n (X s ω) = 1) ∧ ∀ s ≤ t, W s ω = V n s ω := by
    filter_upwards [hX.continuous, ae_all_iff.2 fun n ↦ (hV n).continuous, ae_all_iff.2 fun n ↦ (hV n).zero,
      ae_all_iff.2 fun n ↦ (hV n).hasLocallyFiniteVariation, ae_all_iff.2 fun n ↦ ae_all_iff.2 (hcomp n)]
      with ω cX cV zV vV hω t
    obtain ⟨M, hM⟩ := hq1 ((fun s ↦ X s ω) '' Set.Icc 0 t) (isCompact_Icc.image cX)
    have h1 : ∀ n ≥ M, ∀ s ≤ t, q n (X s ω) = 1 := fun n hn s hs ↦ hM n hn _ ⟨s, ⟨zero_le, hs⟩, rfl⟩
    refine ⟨M, h1 M le_rfl, fun s hs ↦ ?_⟩
    have h2 : ∀ n ≥ M, V n s ω = V M s ω := fun n hn ↦
      (pathIntegral_of_eq_one (vV n) (cV n) (zV n) fun r hr ↦ h1 M le_rfl r (hr.trans hs)).symm.trans
        ((hω n M s).trans (pathIntegral_of_eq_one (vV M) (cV M) (zV M) fun r hr ↦ h1 n hn r (hr.trans hs)))
    exact (limsup_congr ((eventually_ge_atTop M).mono h2)).trans (limsup_const _)
  have hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω := by
    filter_upwards [hW, ae_all_iff.2 fun n ↦ (hV n).continuous] with ω h cV
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    obtain ⟨n, -, hn⟩ := h (t + 1)
    refine (cV n).continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds (lt_add_one t)] with s hs using (hn s (le_of_lt hs)).symm
  have hWv : HasLocallyFiniteVariation P W := by
    filter_upwards [hW, ae_all_iff.2 fun n ↦ (hV n).hasLocallyFiniteVariation] with ω h vV s t hs ht
    obtain ⟨n, -, hn⟩ := h t
    rw [BoundedVariationOn, eVariationOn.eq_of_eqOn (f' := fun r ↦ V n r ω) fun r hr ↦ hn r hr.2.2]
    exact vV n s t hs ht
  refine ⟨W, hX, fun t ↦ ?_, hWc, ?_, hWv, fun N' k a' f' g' C' hk hC' ↦ ?_⟩
  · let : MeasurableSpace Ω := 𝓕 t
    exact Measurable.limsup fun n ↦ (hV n).adapted t
  · filter_upwards [hW, ae_all_iff.2 fun n ↦ (hV n).zero] with ω h zV
    obtain ⟨n, -, hn⟩ := h 0
    rw [hn 0 le_rfl, zV n]
  · have h1 : ∀ n, _ := fun n ↦ BracketVersions.integral_eq (hV n) (k := k) (a := fun i ↦ q n * a' i)
      (fun x u v ↦ (mul_left_comm (k x) (q n x) (b x u v)).trans (by
        rw [hk x u v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm)) hC'
    filter_upwards [hW, hWc, hWv, ae_all_iff.2 fun n ↦ (hV n).continuous,
      ae_all_iff.2 fun n ↦ (hV n).hasLocallyFiniteVariation, ae_all_iff.2 h1] with ω h cW vW cV vV hω t
    obtain ⟨n, hn1, hn⟩ := h t
    refine (pathIntegral_congr_on_Icc vW cW.isRightContinuous (vV n) (cV n).isRightContinuous hn).trans
      ((hω n t).trans (Finset.sum_congr rfl fun i _ ↦ pathIntegral_congr _ fun s _ hs ↦ ?_))
    exact (congrArg (· * a' i (X s ω)) (hn1 s hs)).trans (one_mul _)

end Versions

/-! ### The covariation process of a smooth bilinear form -/

section Covariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 35.1, existence: for a semimartingale `X` in `S` and any smooth
bilinear form `b`, the covariation process `b[X]` exists, and two versions of it are equal almost
surely, at all times together. A process is a version iff it is adapted and equal to a version
almost surely, at all times together. -/
theorem exists_isManifoldCovariation_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (b : SmoothBilinearForm I S) :
    (∃ V : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P X b V) ∧
      ∀ V V' : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P X b V →
        (IsManifoldCovariation I 𝓕 P X b V' ↔ Adapted 𝓕 V' ∧ Indistinguishable P V' V) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : Nonempty S := ⟨X 0 ω₀⟩
  obtain ⟨q, hq1, hq⟩ := BracketVersions.exists_plateaus b
  exact ⟨BracketVersions.existence h𝓕 hX hq1 hq, fun V V' hV ↦ BracketVersions.version_iff h𝓕 hq1 hq hV⟩

end Covariation

end Kallenberg.Internal.StochasticGeometry
