/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import Kallenberg.Internal.Feller.ResolventEquation

/-! # Auxiliary results: Density and operator determination

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Products`. -/

@[expose] public section

open Filter
open scoped ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace TensorDensity

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- Package a compactly supported continuous real function as a function vanishing at infinity. -/
private noncomputable def ofCompactSupport (f : C(X, ℝ)) (hf : HasCompactSupport f) : C₀(X, ℝ) where
  toContinuousMap := f
  zero_at_infty' := hf.is_zero_at_infty

end Basic

section Bumps

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

/-- A function vanishing at infinity that takes the value `1` at a given point. -/
private theorem exists_apply_eq_one (x : X) : ∃ f : C₀(X, ℝ), f x = 1 := by
  obtain ⟨f, hf1, -, hfs, -⟩ := exists_continuous_one_zero_of_isCompact
    (s := {x}) (t := ∅) isCompact_singleton isClosed_empty (Set.disjoint_empty _)
  exact ⟨ofCompactSupport f hfs, hf1 (Set.mem_singleton x)⟩

/-- A function vanishing at infinity that separates two distinct points. -/
private theorem exists_apply_eq_one_eq_zero {x y : X} (hxy : x ≠ y) :
    ∃ f : C₀(X, ℝ), f x = 1 ∧ f y = 0 := by
  obtain ⟨f, hf1, hf0, hfs, -⟩ := exists_continuous_one_zero_of_isCompact
    (s := {x}) (t := {y}) isCompact_singleton isClosed_singleton (by
      rw [Set.disjoint_singleton]
      exact hxy)
  exact ⟨ofCompactSupport f hfs, hf1 (Set.mem_singleton x), hf0 (Set.mem_singleton y)⟩

end Bumps

section TensorProducts

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- The set of pure tensor products in `C₀(S × S', ℝ)`. -/
private def pureTensors : Set C₀(S × S', ℝ) :=
  {h | ∃ (f : C₀(S, ℝ)) (g : C₀(S', ℝ)), ∀ p, h p = f p.1 * g p.2}

/-- The pointwise product of a function in `C₀(S, ℝ)` and a function in `C₀(S', ℝ)` is a
function vanishing at infinity on `S × S'`. -/
theorem tensor (f : C₀(S, ℝ)) (g : C₀(S', ℝ)) :
    ∃ h : C₀(S × S', ℝ), ∀ p, h p = f p.1 * g p.2 := by
  let h₀ : C(S × S', ℝ) :=
    { toFun := fun p => f p.1 * g p.2
      continuous_toFun := (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd) }
  refine ⟨{ toContinuousMap := h₀, zero_at_infty' := ?_ }, fun p => rfl⟩
  exact tendsto_mul_cocompact_nhds_zero f.continuous g.continuous
    (zero_at_infty f) (zero_at_infty g)

/-- Pure tensor products are closed under pointwise multiplication. -/
private theorem pureTensors_mul_mem {h k : C₀(S × S', ℝ)}
    (hh : h ∈ pureTensors) (hk : k ∈ pureTensors) : h * k ∈ pureTensors := by
  obtain ⟨f, g, hh⟩ := hh
  obtain ⟨f', g', hk⟩ := hk
  refine ⟨f * f', g * g', fun p ↦ ?_⟩
  rw [ZeroAtInftyContinuousMap.mul_apply, hh p, hk p,
    ZeroAtInftyContinuousMap.mul_apply, ZeroAtInftyContinuousMap.mul_apply]
  ring

/-- A submodule spanned by a multiplicatively closed set is closed under multiplication. -/
private theorem mul_mem_span_of_mul_mem {P : Set C₀(S × S', ℝ)}
    (hP : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P)
    {x y : C₀(S × S', ℝ)}
    (hx : x ∈ Submodule.span ℝ P) (hy : y ∈ Submodule.span ℝ P) :
    x * y ∈ Submodule.span ℝ P := by
  refine Submodule.span_induction (p := fun z _ ↦ z * y ∈ Submodule.span ℝ P) ?_ ?_ ?_ ?_ hx
  · intro a ha
    refine Submodule.span_induction (p := fun w _ ↦ a * w ∈ Submodule.span ℝ P) ?_ ?_ ?_ ?_ hy
    · intro b hb
      exact Submodule.subset_span (hP a ha b hb)
    · simp
    · intro b c _ _ hb hc
      rw [mul_add]
      exact Submodule.add_mem _ hb hc
    · intro r b _ hb
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r hb
  · simp
  · intro a b _ _ ha hb
    rw [add_mul]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r ha

/-- The span of pure tensor products is closed under pointwise multiplication. -/
private theorem spanTensors_mul_mem {h k : C₀(S × S', ℝ)}
    (hh : h ∈ Submodule.span ℝ pureTensors) (hk : k ∈ Submodule.span ℝ pureTensors) :
    h * k ∈ Submodule.span ℝ pureTensors :=
  mul_mem_span_of_mul_mem (fun _ hx _ hy ↦ pureTensors_mul_mem hx hy) hh hk

end TensorProducts

section Separation

variable {S S' : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [T2Space S]
  [TopologicalSpace S'] [LocallyCompactSpace S'] [T2Space S']

/-- Pure tensor products separate points of the one-point compactification. -/
private theorem pureTensors_separates (x y : OnePoint (S × S')) (hxy : x ≠ y) :
    ∃ h ∈ pureTensors (S := S) (S' := S'), h.toOnePoint x ≠ h.toOnePoint y := by
  induction x using OnePoint.rec with
  | infty =>
      induction y using OnePoint.rec with
      | infty => exact (hxy rfl).elim
      | coe q =>
          obtain ⟨a, b⟩ := q
          obtain ⟨f, hf⟩ := exists_apply_eq_one a
          obtain ⟨g, hg⟩ := exists_apply_eq_one b
          obtain ⟨h, hh⟩ := tensor f g
          refine ⟨h, ⟨f, g, hh⟩, ?_⟩
          rw [ZeroAtInftyContinuousMap.toOnePoint_infty, ZeroAtInftyContinuousMap.toOnePoint_coe,
            hh (a, b)]
          simp [hf, hg]
  | coe p =>
      induction y using OnePoint.rec with
      | infty =>
          obtain ⟨a, b⟩ := p
          obtain ⟨f, hf⟩ := exists_apply_eq_one a
          obtain ⟨g, hg⟩ := exists_apply_eq_one b
          obtain ⟨h, hh⟩ := tensor f g
          refine ⟨h, ⟨f, g, hh⟩, ?_⟩
          rw [ZeroAtInftyContinuousMap.toOnePoint_coe, ZeroAtInftyContinuousMap.toOnePoint_infty,
            hh (a, b)]
          simp [hf, hg]
      | coe q =>
          obtain ⟨a, b⟩ := p
          obtain ⟨a', b'⟩ := q
          have hne : (a, b) ≠ (a', b') := by
            intro hEq
            exact hxy (congrArg (fun r : S × S' ↦ (r : OnePoint (S × S'))) hEq)
          by_cases ha : a = a'
          · have hb : b ≠ b' := by
              intro hb
              exact hne (Prod.ext ha hb)
            obtain ⟨f, hf⟩ := exists_apply_eq_one a
            obtain ⟨g, hg1, hg0⟩ := exists_apply_eq_one_eq_zero hb
            obtain ⟨h, hh⟩ := tensor f g
            refine ⟨h, ⟨f, g, hh⟩, ?_⟩
            subst ha
            rw [ZeroAtInftyContinuousMap.toOnePoint_coe, ZeroAtInftyContinuousMap.toOnePoint_coe,
              hh (a, b), hh (a, b')]
            simp [hf, hg1, hg0]
          · obtain ⟨f, hf1, hf0⟩ := exists_apply_eq_one_eq_zero ha
            obtain ⟨g, hg⟩ := exists_apply_eq_one b
            obtain ⟨h, hh⟩ := tensor f g
            refine ⟨h, ⟨f, g, hh⟩, ?_⟩
            rw [ZeroAtInftyContinuousMap.toOnePoint_coe, ZeroAtInftyContinuousMap.toOnePoint_coe,
              hh (a, b), hh (a', b')]
            simp [hf1, hf0, hg]

end Separation

section Adjoin

variable {X : Type*} [TopologicalSpace X]

/-- An element of the algebra generated by a multiplicatively closed submodule is a constant plus
an element of the submodule. -/
private theorem exists_scalar_add_of_mem_adjoin
    {W : Submodule ℝ C(OnePoint X, ℝ)}
    (hW : ∀ w₁ w₂ : C(OnePoint X, ℝ), w₁ ∈ W → w₂ ∈ W → w₁ * w₂ ∈ W)
    {a : C(OnePoint X, ℝ)} (ha : a ∈ Algebra.adjoin ℝ (W : Set C(OnePoint X, ℝ))) :
    ∃ (c : ℝ) (w : C(OnePoint X, ℝ)), w ∈ W ∧ a = c • 1 + w := by
  induction ha using Algebra.adjoin_induction with
  | mem w hw => exact ⟨0, w, hw, by simp⟩
  | algebraMap r => exact ⟨r, 0, W.zero_mem, by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨c₁, w₁, hw₁, rfl⟩ := ihx
      obtain ⟨c₂, w₂, hw₂, rfl⟩ := ihy
      refine ⟨c₁ + c₂, w₁ + w₂, W.add_mem hw₁ hw₂, ?_⟩
      rw [add_smul]
      abel
  | mul x y _ _ ihx ihy =>
      obtain ⟨c₁, w₁, hw₁, rfl⟩ := ihx
      obtain ⟨c₂, w₂, hw₂, rfl⟩ := ihy
      refine ⟨c₁ * c₂, c₁ • w₂ + c₂ • w₁ + w₁ * w₂,
        W.add_mem (W.add_mem (W.smul_mem c₁ hw₂) (W.smul_mem c₂ hw₁)) (hW w₁ w₂ hw₁ hw₂), ?_⟩
      ext x
      simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.one_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      ring

end Adjoin

section Dense

variable {S S' : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [T2Space S]
  [TopologicalSpace S'] [LocallyCompactSpace S'] [T2Space S']

/-- The linear span of the elementary tensor products `p ↦ f p.1 * g p.2` is dense in
`C₀(S × S', ℝ)`. -/
theorem dense :
    Dense (↑(Submodule.span ℝ {h : C₀(S × S', ℝ) | ∃ (f : C₀(S, ℝ)) (g : C₀(S', ℝ)), ∀ p, h p = f p.1 * g p.2}) :
      Set C₀(S × S', ℝ)) := by
  show Dense (↑(Submodule.span ℝ (pureTensors (S := S) (S' := S'))) : Set C₀(S × S', ℝ))
  rw [Metric.dense_iff]
  intro φ ε hε
  let T : C₀(S × S', ℝ) →ₗ[ℝ] C(OnePoint (S × S'), ℝ) :=
    ZeroAtInftyContinuousMap.toOnePointLinearMap (S × S') ℝ ℝ
  let W : Submodule ℝ C(OnePoint (S × S'), ℝ) :=
    (Submodule.span ℝ (pureTensors (S := S) (S' := S'))).map T
  have hW : ∀ w₁ w₂ : C(OnePoint (S × S'), ℝ), w₁ ∈ W → w₂ ∈ W → w₁ * w₂ ∈ W := by
    intro w₁ w₂ hw₁ hw₂
    change w₁ ∈ (Submodule.span ℝ (pureTensors (S := S) (S' := S'))).map T at hw₁
    change w₂ ∈ (Submodule.span ℝ (pureTensors (S := S) (S' := S'))).map T at hw₂
    change w₁ * w₂ ∈ (Submodule.span ℝ (pureTensors (S := S) (S' := S'))).map T
    rw [Submodule.mem_map] at hw₁ hw₂ ⊢
    obtain ⟨v₁, hv₁, rfl⟩ := hw₁
    obtain ⟨v₂, hv₂, rfl⟩ := hw₂
    exact ⟨v₁ * v₂, spanTensors_mul_mem hv₁ hv₂, ZeroAtInftyContinuousMap.toOnePoint_mul v₁ v₂⟩
  let A : Subalgebra ℝ C(OnePoint (S × S'), ℝ) := Algebra.adjoin ℝ (W : Set C(OnePoint (S × S'), ℝ))
  have hAsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨h, hh, hhne⟩ := pureTensors_separates x y hxy
    have hmemW : h.toOnePoint ∈ W := by
      change h.toOnePoint ∈ (Submodule.span ℝ (pureTensors (S := S) (S' := S'))).map T
      rw [Submodule.mem_map]
      exact ⟨h, Submodule.subset_span hh, rfl⟩
    have hmemA : h.toOnePoint ∈ A := Algebra.subset_adjoin hmemW
    exact ⟨(h.toOnePoint : OnePoint (S × S') → ℝ), ⟨h.toOnePoint, hmemA, rfl⟩, hhne⟩
  obtain ⟨a, ha_near⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hAsep φ.toOnePoint
      (ε / 2) (half_pos hε)
  obtain ⟨c, w, hwW, haw⟩ := exists_scalar_add_of_mem_adjoin hW a.2
  have hwW' : w ∈ (Submodule.span ℝ (pureTensors (S := S) (S' := S'))).map T := hwW
  rw [Submodule.mem_map] at hwW'
  obtain ⟨v, hv, hTv⟩ := hwW'
  have hw_infty : w OnePoint.infty = 0 := by
    rw [← hTv]
    exact ZeroAtInftyContinuousMap.toOnePoint_infty v
  have hc : |c| < ε / 2 := by
    have hval : c = ((a : C(OnePoint (S × S'), ℝ)) - φ.toOnePoint) OnePoint.infty := by
      have haw' : (a : C(OnePoint (S × S'), ℝ)) = c • 1 + w := haw
      rw [haw']
      simp [ZeroAtInftyContinuousMap.toOnePoint_infty, hw_infty]
    rw [hval]
    calc ‖((a : C(OnePoint (S × S'), ℝ)) - φ.toOnePoint) OnePoint.infty‖
        ≤ ‖(a : C(OnePoint (S × S'), ℝ)) - φ.toOnePoint‖ := ContinuousMap.norm_coe_le_norm _ _
      _ < ε / 2 := ha_near
  have hw_sub : w = (a : C(OnePoint (S × S'), ℝ)) - c • 1 := by
    have haw' : (a : C(OnePoint (S × S'), ℝ)) = c • 1 + w := haw
    rw [haw']
    abel
  have hdist : dist v φ < ε := by
    calc dist v φ = dist v.toOnePoint φ.toOnePoint :=
          (Kallenberg.Internal.Feller.isometry_toOnePoint.dist_eq v φ).symm
      _ = dist w φ.toOnePoint := by
            change dist (T v) φ.toOnePoint = dist w φ.toOnePoint
            rw [hTv]
      _ = dist ((a : C(OnePoint (S × S'), ℝ)) - c • 1) φ.toOnePoint := by rw [← hw_sub]
      _ = ‖((a : C(OnePoint (S × S'), ℝ)) - c • 1) - φ.toOnePoint‖ := dist_eq_norm _ _
      _ = ‖(a : C(OnePoint (S × S'), ℝ)) - φ.toOnePoint - c • 1‖ := by abel_nf
      _ ≤ ‖(a : C(OnePoint (S × S'), ℝ)) - φ.toOnePoint‖ + ‖c • 1‖ := norm_sub_le _ _
      _ = ‖(a : C(OnePoint (S × S'), ℝ)) - φ.toOnePoint‖ + |c| := by
            rw [norm_smul, Real.norm_eq_abs, norm_one, mul_one]
      _ < ε / 2 + ε / 2 := add_lt_add ha_near hc
      _ = ε := add_halves ε
  refine ⟨v, ?_, hv⟩
  exact hdist

end Dense

end TensorDensity

end Kallenberg.Internal.OneDimensionalDiffusions
