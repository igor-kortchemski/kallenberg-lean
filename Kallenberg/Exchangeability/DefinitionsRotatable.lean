/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Kallenberg.Measure.Definitions
public import Kallenberg.Exchangeability.DefinitionsArray
public import Kallenberg.Exchangeability.DefinitionsProcess

/-! # Rotatable arrays and marked partitions

[kallenberg2021], Chapter 28. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

/-! ### Definitions -/

namespace ProbabilityTheory

/-! #### Arrays on finite sets -/

section Sets

variable {T E S : Type*} {d : ℕ∞}

/-- The empty set, as an element of the index set `T̃^d`. -/
def SetIndex.empty : SetIndex T d := ⟨∅, by simp⟩

/-- The set `{i}`, as an element of the index set `T̃²`. -/
def SetIndex.single (i : T) : SetIndex T (2 : ℕ) := ⟨{i}, by simp⟩

/-- The set `{i, j}`, as an element of the index set `T̃²`. It is the same for `(i, j)` and for
`(j, i)`. -/
def SetIndex.pair [DecidableEq T] (i j : T) : SetIndex T (2 : ℕ) := ⟨{i, j}, Nat.cast_le.2 Finset.card_le_two⟩

/-- [kallenberg2021], formulas (8) and (15) of Chapter 28: the array `y_J = f (x̂_J)` on `T̃^d`, for
a coding function `f` and an array `x`. -/
def CodingFamily.codedArray [LinearOrder T] (f : CodingFamily E S) (x : SetIndex T d → E) (J : SetIndex T d) : S :=
  f J.toTupleIndex.length (arrayHat x J.toTupleIndex)

variable {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]

/-- [kallenberg2021], before Lemma 28.13, for contractable arrays: an array on `T̃^d` is
representable if it has the law of `(f (ξ̂_J))_J` for some coding function `f`, where `ξ` is the
canonical U-array on `T̃^d`. This is `HasUniformCoding` for arrays on finite sets. On an extension
of the space the equality in law becomes an almost sure equality, see
`hasUniformCodingOnSets_iff_exists_extension`. -/
def HasUniformCodingOnSets [LinearOrder T] (X : SetIndex T d → Ω → S) (P : Measure Ω) : Prop :=
  AEMeasurable (fun ω J ↦ X J ω) P ∧ ∃ f : CodingFamily I S, (∀ n, Measurable (f n)) ∧
    P.map (fun ω J ↦ X J ω) = (Measure.infinitePi fun _ : SetIndex T d ↦ (volume : Measure I)).map fun x J ↦ f.codedArray x J

/-- [kallenberg2021], Lemma 28.16: the pair `(X, Y)` of an array `X` on `T̃^d` and an array `Y` on
`T̃^{d'}` is contractable: for every `n` its restrictions to the subsets of `{k 0 < ⋯ < k (n - 1)}`
have the same law for all the increasing sequences `k`. For `d = d'` this is `IsContractableOnSets`
for the array `(X_J, Y_J)`, see `isContractableOnSetsPair_iff_prodMk`. -/
def IsContractableOnSetsPair [Preorder T] {d' : ℕ∞} {S' : Type*} [MeasurableSpace S'] (X : SetIndex T d → Ω → S) (Y : SetIndex T d' → Ω → S')
    (P : Measure Ω) : Prop :=
  ∀ (n : ℕ) (p q : Fin n ↪o T),
    IdentDistrib (fun ω ↦ (fun J : SetIndex (Fin n) d ↦ X (J.map p.toEmbedding) ω, fun J : SetIndex (Fin n) d' ↦ Y (J.map p.toEmbedding) ω))
      (fun ω ↦ (fun J : SetIndex (Fin n) d ↦ X (J.map q.toEmbedding) ω, fun J : SetIndex (Fin n) d' ↦ Y (J.map q.toEmbedding) ω)) P P

end Sets

/-! #### Arrays whose coordinates may be absent, and the shell σ-field -/

section Separate

variable {ι T E S : Type*}

/-- [kallenberg2021], before Corollary 28.7: the set `I` of the coordinates of `k ∈ ℤ₊^d` that are
in `ℕ`, that is, not absent. The sub-array `ξ^I` of the book is made of the entries `ξ_k` with
`presentCoords k = I`. -/
def presentCoords [Fintype ι] (k : ι → Option T) : Finset ι :=
  Finset.univ.filter fun i ↦ (k i).isSome

/-- [kallenberg2021], before Corollary 28.2 and in Corollary 28.7: the relation `h ⊂ k` in `ℤ₊^d`:
some coordinates of `k` are replaced by "absent". The entries of `ξ̂_k` are the `ξ_h` with `h ⊂ k`.
-/
def IsSubindex (h k : ι → Option T) : Prop :=
  ∀ i, h i = none ∨ h i = k i

/-- [kallenberg2021], Corollary 28.7 (i): the array `y_k = f (x̂_k)` on `ℤ₊^d`. The number of
variables in `x̂_k` depends on the set `I` of the coordinates of `k` in `ℕ`; there is one function
`f I` for each `I`. The book writes one function `f` for all `k`. -/
def faceCodedArray [Fintype ι] [DecidableEq ι] (f : Finset ι → (Finset ι → E) → S) (x : (ι → Option T) → E) (k : ι → Option T) : S :=
  f (presentCoords k) (separateHat x k)

/-- The array `X` on `T²`, indexed by the maps `Fin 2 → T` instead of two variables. -/
def finTwoArray {α : Type*} (X : T → T → α) (k : Fin 2 → T) : α :=
  X (k 0) (k 1)

variable {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]

/-- [kallenberg2021], Proposition 28.6: an array on `ℤ₊^d` is separately exchangeable under
permutations on `ℕ`: its law is invariant when a permutation of `ℕ` is applied to each coordinate,
the coordinate `0` (here `none`) being fixed. -/
def IsSeparatelyExchangeableOnOption (X : (ι → Option T) → Ω → S) (P : Measure Ω) : Prop :=
  IsInvariantInLaw X (Set.range fun (p : ι → Equiv.Perm T) (k : ι → Option T) (i : ι) ↦ (k i).map (p i)) P

/-- [kallenberg2021], before Proposition 28.6: the shell σ-field `𝓢(X) = ⋂_n σ{X_k ; max_i k_i ≥ n}`
of an array on `ℕ^d`. It is not completed. -/
@[instance_reducible]
def shellField (X : (ι → ℕ) → Ω → S) : MeasurableSpace Ω :=
  ⨅ n : ℕ, ⨆ (k : ι → ℕ) (_ : ∃ i, n ≤ k i), MeasurableSpace.comap (X k) inferInstance

/-- [kallenberg2021], Theorem 28.17 (vi): the array `X` is `𝓢`-measurable, for its shell σ-field
`𝓢`: every event `{X_{ij} ∈ B}` is equal, up to a null set, to an event of `𝓢`. The null sets cannot
be avoided, since `X` is given only almost surely. This is the measurability for the completion of
`𝓢`, see `isShellMeasurable_iff_measurable_completionWithin`. -/
def IsShellMeasurable (X : ℕ → ℕ → Ω → S) (P : Measure Ω) : Prop :=
  ∀ (i j : ℕ) (B : Set S), MeasurableSet B → ∃ A, MeasurableSet[shellField (finTwoArray X)] A ∧ X i j ⁻¹' B =ᵐ[P] A

/-- [kallenberg2021], before Theorem 28.17: the array `X` on `ℕ²` is dissociated: for all `m` and
`n`, the entries `X_{ij}` with `i < m`, `j < n` are independent of the entries with `i ≥ m`,
`j ≥ n`. -/
def IsDissociated (X : ℕ → ℕ → Ω → S) (P : Measure Ω) : Prop :=
  ∀ m n : ℕ, Indep (⨆ (t : ℕ × ℕ) (_ : t.1 < m ∧ t.2 < n), MeasurableSpace.comap (X t.1 t.2) inferInstance)
    (⨆ (t : ℕ × ℕ) (_ : m ≤ t.1 ∧ n ≤ t.2), MeasurableSpace.comap (X t.1 t.2) inferInstance) P

/-- [kallenberg2021], Theorem 28.17 and Lemma 28.20: the σ-field generated by the restriction `X⁻`
to `ℤ₋²` of an array on `ℤ²`. The book's `ℤ₋ = {…, -1, 0}` is the set of the integers `k < 0`. -/
@[instance_reducible]
def negativeQuadrantField (X : ℤ → ℤ → Ω → S) : MeasurableSpace Ω :=
  ⨆ (t : ℤ × ℤ) (_ : t.1 < 0 ∧ t.2 < 0), MeasurableSpace.comap (X t.1 t.2) inferInstance

/-- [kallenberg2021], formula (4) of Chapter 28: `X_{ij} = f (α, ξ_i, η_j, ζ_{ij})` almost surely,
where `f` is measurable and `α`, the `ξ_i`, the `η_j` and the `ζ_{ij}` are i.i.d. uniform on
`[0, 1]`. -/
structure IsSeparateCoding (X : ℕ → ℕ → Ω → S) (f : I × I × I × I → S) (α : Ω → I) (ξ η : ℕ → Ω → I) (ζ : ℕ → ℕ → Ω → I) (P : Measure Ω) :
    Prop where
  measurable : Measurable f
  isUniformFamily : IsUniformFamily
    (fun o : Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ) ↦ o.elim α (Sum.elim ξ (Sum.elim η fun t : ℕ × ℕ ↦ ζ t.1 t.2))) P
  ae_eq : ∀ i j, ∀ᵐ ω ∂P, X i j ω = f (α ω, ξ i ω, η j ω, ζ i j ω)

/-- [kallenberg2021], Theorem 28.17: the σ-field `σ(α, ξ, η)` generated by one variable and two
sequences. -/
@[instance_reducible]
def rowColumnField (α : Ω → I) (ξ η : ℕ → Ω → I) : MeasurableSpace Ω :=
  MeasurableSpace.comap α inferInstance ⊔ (⨆ i, MeasurableSpace.comap (ξ i) inferInstance) ⊔ ⨆ j, MeasurableSpace.comap (η j) inferInstance

end Separate

/-! #### Rotatable arrays and Gaussian series -/

section Rotations

variable {Ω : Type*} {m : MeasurableSpace Ω} {T : Type*}

/-- [kallenberg2021], before Theorem 28.19: a real array is separately rotatable if `(U ⊗ V) X` has
the law of `X` for all the orthogonal matrices `U`, `V` acting on finitely many coordinates. As in
`IsRotatable`, this is stated on finite patterns: for all distinct rows `k 0, …, k (n - 1)`, all
distinct columns `l 0, …, l (n' - 1)`, and all orthogonal `U` and `V` of orders `n` and `n'`. For
the form of the book, on `ℕ²`, see `isSeparatelyRotatable_iff_forall_extendMatrix`. The index set
may be `ℤ`, as in Lemma 28.20. -/
def IsSeparatelyRotatable (X : T → T → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (n n' : ℕ) (k : Fin n ↪ T) (l : Fin n' ↪ T) (U : Matrix.orthogonalGroup (Fin n) ℝ) (V : Matrix.orthogonalGroup (Fin n') ℝ),
    IdentDistrib
      (fun ω (t : Fin n × Fin n') ↦
        ∑ a, ∑ b, (U : Matrix (Fin n) (Fin n) ℝ) t.1 a * (V : Matrix (Fin n') (Fin n') ℝ) t.2 b * X (k a) (l b) ω)
      (fun ω (t : Fin n × Fin n') ↦ X (k t.1) (l t.2) ω) P P

/-- [kallenberg2021], before Theorem 28.19: a real array is jointly rotatable if `(U ⊗ U) X` has the
law of `X` for all the orthogonal matrices `U` acting on finitely many coordinates. It is stated on
finite patterns, like `IsSeparatelyRotatable`. -/
def IsJointlyRotatable (X : T → T → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (n : ℕ) (k : Fin n ↪ T) (U : Matrix.orthogonalGroup (Fin n) ℝ),
    IdentDistrib
      (fun ω (t : Fin n × Fin n) ↦
        ∑ a, ∑ b, (U : Matrix (Fin n) (Fin n) ℝ) t.1 a * (U : Matrix (Fin n) (Fin n) ℝ) t.2 b * X (k a) (k b) ω)
      (fun ω (t : Fin n × Fin n) ↦ X (k t.1) (k t.2) ω) P P

/-- [kallenberg2021], before Theorem 28.19: a matrix `U` of order `n`, extended to `ℕ²` by
`U_{ij} = δ_{ij}` for `max i j ≥ n`. -/
def extendMatrix {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (i j : ℕ) : ℝ :=
  if h : i < n ∧ j < n then U ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0

/-- [kallenberg2021], before Theorem 28.19, the G-arrays: the random variables `ξ i` are independent
with the law `N(0, 1)`. Compare `IsUniformFamily`. -/
structure IsStandardGaussianFamily {ι : Type*} (ξ : ι → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ i, Measurable (ξ i)
  hasLaw : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P
  iIndepFun : iIndepFun ξ P

/-- [kallenberg2021], Theorem 28.19 (i): the random variables of the representation: `ξ`, `η`, `ζ`
are independent G-arrays on `ℕ²`, the group `(σ, α)` of the coefficients is independent of
`(ξ, η, ζ)`, and `∑ α_k² < ∞` almost surely. Nothing is said of the dependence between
`σ, α_0, α_1, …`, nor of their signs. -/
structure IsSeparateGaussianSystem (σ : Ω → ℝ) (α : ℕ → Ω → ℝ) (ξ η ζ : ℕ → ℕ → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable_noise : Measurable σ
  measurable_coefficient : ∀ k, Measurable (α k)
  isStandardGaussianFamily : IsStandardGaussianFamily
    (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2) (Sum.elim (fun t : ℕ × ℕ ↦ η t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P
  indepFun_coefficients : IndepFun (fun ω ↦ (σ ω, fun k ↦ α k ω))
    (fun ω ↦ (fun t : ℕ × ℕ ↦ ξ t.1 t.2 ω, fun t : ℕ × ℕ ↦ η t.1 t.2 ω, fun t : ℕ × ℕ ↦ ζ t.1 t.2 ω)) P
  ae_summable : ∀ᵐ ω ∂P, Summable fun k ↦ α k ω ^ 2

/-- [kallenberg2021], Theorem 28.19 (i): the partial sum `σ ζ_{ij} + ∑_{k < n} α_k ξ_{ki} η_{kj}`.
-/
noncomputable def separateGaussianSum (σ : Ω → ℝ) (α : ℕ → Ω → ℝ) (ξ η ζ : ℕ → ℕ → Ω → ℝ) (n i j : ℕ) (ω : Ω) : ℝ :=
  σ ω * ζ i j ω + ∑ k ∈ Finset.range n, α k ω * ξ k i ω * η k j ω

/-- [kallenberg2021], Theorem 28.19 (ii): the random variables of the representation: `ξ` and `ζ`
are independent G-arrays on `ℕ²`, the group `(ρ, σ, σ', α)` of the coefficients is independent of
`(ξ, ζ)`, and `∑ α_{hk}² < ∞` almost surely. The dependence between the coefficients is arbitrary.
-/
structure IsJointGaussianSystem (ρ σ σ' : Ω → ℝ) (α : ℕ → ℕ → Ω → ℝ) (ξ ζ : ℕ → ℕ → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable_diagonal : Measurable ρ
  measurable_noise : Measurable σ
  measurable_noise' : Measurable σ'
  measurable_coefficient : ∀ h k, Measurable (α h k)
  isStandardGaussianFamily : IsStandardGaussianFamily (Sum.elim (fun t : ℕ × ℕ ↦ ξ t.1 t.2) fun t : ℕ × ℕ ↦ ζ t.1 t.2) P
  indepFun_coefficients : IndepFun (fun ω ↦ (ρ ω, σ ω, σ' ω, fun t : ℕ × ℕ ↦ α t.1 t.2 ω))
    (fun ω ↦ (fun t : ℕ × ℕ ↦ ξ t.1 t.2 ω, fun t : ℕ × ℕ ↦ ζ t.1 t.2 ω)) P
  ae_summable : ∀ᵐ ω ∂P, Summable fun t : ℕ × ℕ ↦ α t.1 t.2 ω ^ 2

/-- [kallenberg2021], Theorem 28.19 (ii): the partial sum
`ρ δ_{ij} + σ ζ_{ij} + σ' ζ_{ji} + ∑_{h, k < n} α_{hk} (ξ_{hi} ξ_{kj} - δ_{ij} δ_{hk})`, over a
square of indices `h`, `k`. -/
noncomputable def jointGaussianSum (ρ σ σ' : Ω → ℝ) (α : ℕ → ℕ → Ω → ℝ) (ξ ζ : ℕ → ℕ → Ω → ℝ) (n i j : ℕ) (ω : Ω) : ℝ :=
  (if i = j then ρ ω else 0) + σ ω * ζ i j ω + σ' ω * ζ j i ω +
    ∑ h ∈ Finset.range n, ∑ k ∈ Finset.range n, α h k ω * (ξ h i ω * ξ k j ω - if i = j ∧ h = k then 1 else 0)

end Rotations

/-! #### Marked partitions -/

section Partitions

variable {Ω ι S : Type*}

/-- [kallenberg2021], before Theorem 28.23: a random partition of `ι` with marks in `S`. The
partition is given by the random equivalence relation `r`, "`i` and `j` are in the same class", and
the mark of the class of `i` is `κ i`; it is the same for all the elements of the class. The array
`κ_i 1{i ∼ j}` has a meaning only if `S` has a zero, and it does not show the classes whose mark is
`0`, see `exists_ne_and_mul_indicator_eq`. -/
structure IsMarkedPartition [MeasurableSpace Ω] [MeasurableSpace S] (r : Ω → Setoid ι) (κ : ι → Ω → S) : Prop where
  measurableSet_rel : ∀ i j, MeasurableSet {ω | (r ω).r i j}
  measurable_mark : ∀ i, Measurable (κ i)
  mark_eq : ∀ ω i j, (r ω).r i j → κ i ω = κ j ω

/-- [kallenberg2021], before Theorem 28.23: the array `X` on `ι²` of a marked partition. The entry
`X_{ij}` is the pair of the truth value of `i ∼ j` and of the mark of `i`. It has the same
information as the partition with its marks. -/
def markedPartitionArray (r : Ω → Setoid ι) (κ : ι → Ω → S) (t : ι × ι) (ω : Ω) : Prop × S :=
  ((r ω).r t.1 t.2, κ t.1 ω)

/-- [kallenberg2021], before Theorem 28.23: for a class `F` of maps of `ι`, a marked partition is
`F`-symmetric if its array `X` satisfies `X ∘ p =ᵈ X` for all `p ∈ F`, where
`(X ∘ p)_{ij} = X_{p i, p j}`. The identity is added to `F`, since `IsInvariantInLaw` compares the
maps with each other. The partition is exchangeable if `F` is the class of the permutations, and
contractable if `F` is the class of the increasing maps of `ℕ`. -/
def IsSymmetricMarkedPartition {m : MeasurableSpace Ω} [MeasurableSpace S] (F : Set (ι → ι)) (r : Ω → Setoid ι) (κ : ι → Ω → S)
    (P : Measure Ω) : Prop :=
  IsInvariantInLaw (markedPartitionArray r κ) ((fun (p : ι → ι) (t : ι × ι) ↦ (p t.1, p t.2)) '' insert id F) P

/-- [kallenberg2021], before Lemma 28.25: the lead element `m_j(r) = min {i ; i ∼ j}` of the class
of `j`, for a partition of `ℕ` with the relation `r`. -/
noncomputable def leadElement (r : ℕ → ℕ → Prop) (j : ℕ) : ℕ :=
  sInf {i | r i j}

end Partitions

end ProbabilityTheory

namespace Kallenberg

/-! ### Checks of the definitions -/

section ChecksSeparate

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {ι T : Type*} {S : Type v} [MeasurableSpace S]

/-- The shell σ-field is contained in the ambient one. -/
theorem shellField_le {X : (ι → ℕ) → Ω → S} (hX : ∀ k, Measurable (X k)) : shellField X ≤ m :=
  iInf_le_of_le 0 (iSup₂_le fun k _ ↦ (hX k).comap_le)

end ChecksSeparate

/-! ### Theorem 28.17 and Corollary 28.18 -/

section Conditioning

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S] {X : ℕ → ℕ → Ω → S} {f : I × I × I × I → S} {α : Ω → I}
  {ξ η : ℕ → Ω → I} {ζ : ℕ → ℕ → Ω → I}

/-- The σ-field `σ(α, ξ, η)` is contained in the ambient one. -/
theorem rowColumnField_le (hX : IsSeparateCoding X f α ξ η ζ P) : rowColumnField α ξ η ≤ m :=
  sup_le
    (sup_le (hX.isUniformFamily.measurable none).comap_le
      (iSup_le fun i ↦ (hX.isUniformFamily.measurable (some (Sum.inl i))).comap_le))
    (iSup_le fun j ↦ (hX.isUniformFamily.measurable (some (Sum.inr (Sum.inl j)))).comap_le)

end Conditioning

end Kallenberg

