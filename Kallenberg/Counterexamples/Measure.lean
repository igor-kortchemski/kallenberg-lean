/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Kallenberg.Internal.Measure.Topology

/-! # Counterexamples in measure theory and functional analysis

[kallenberg2021], 1.14, 1.17, 1.30, A3.2, A4.4, A4.11.

Each counterexample concerns the reading written in Lean just before it, with exactly the hypotheses
displayed there. It does not establish what the author intended. -/

@[expose] public section

open Filter Function Set
open scoped ENNReal Topology InnerProductSpace
open MeasureTheory

namespace Kallenberg

/-- The tail counting measures used for Corollary 1.17. -/
private noncomputable def tailCount (n : ℕ) : Measure ℕ :=
  Measure.count.restrict (Ici n)

/-- The setwise limit of `tailCount`: zero on finite sets and infinity otherwise. -/
private noncomputable def tailLimit (A : Set ℕ) : ℝ≥0∞ := by
  classical
  exact if A.Finite then 0 else ∞

private lemma tailCount_apply (n : ℕ) {A : Set ℕ} (hA : MeasurableSet A) :
    tailCount n A = Measure.count (A ∩ Ici n) := by
  exact Measure.restrict_apply hA

private lemma tailCount_antitone {A : Set ℕ} (hA : MeasurableSet A) :
    Antitone fun n => tailCount n A := by
  intro m n hmn
  change tailCount n A ≤ tailCount m A
  rw [tailCount_apply m hA, tailCount_apply n hA]
  exact measure_mono (inter_subset_inter_right A (Ici_subset_Ici.mpr hmn))

private lemma tendsto_tailCount {A : Set ℕ} (hA : MeasurableSet A) :
    Tendsto (fun n => tailCount n A) atTop (𝓝 (tailLimit A)) := by
  by_cases hfin : A.Finite
  · simp only [tailLimit, hfin, ite_true]
    obtain ⟨b, hb⟩ := hfin.bddAbove
    apply (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (b + 1)] with n hn
    rw [tailCount_apply n hA]
    have hempty : A ∩ Ici n = ∅ := by
      ext k
      simp only [mem_inter_iff, mem_Ici, mem_empty_iff_false, iff_false]
      intro hk
      have hkb := hb hk.1
      omega
    simp [hempty]
  · have hinf : A.Infinite := hfin
    simp only [tailLimit, hfin, ite_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [] with n
    rw [tailCount_apply n hA]
    symm
    apply Measure.count_apply_infinite
    have heq : A ∩ Ici n = A \ Iio n := by
      ext k
      simp only [mem_inter_iff, mem_Ici, Set.mem_sdiff, mem_Iio, not_lt]
    rw [heq]
    exact hinf.sdiff (Set.finite_Iio n)

/-- [kallenberg2021], Corollary 1.17, decreasing case. A setwise decreasing limit of
sigma-finite measures is asserted to be a measure; convergence is on measurable sets. -/
def SetwiseLimitOfAntitoneMeasuresIsMeasure : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (μ : ℕ → Measure S) (m : Set S → ℝ≥0∞),
    (∀ n, SigmaFinite (μ n)) →
    (∀ A, MeasurableSet A → Antitone fun n => μ n A) →
    (∀ A, MeasurableSet A → Tendsto (fun n => μ n A) atTop (𝓝 (m A))) →
    ∃ ν : Measure S, ∀ A, MeasurableSet A → ν A = m A

/-- [kallenberg2021], Corollary 1.17, decreasing case, counterexample to the reading without a
finiteness hypothesis: tail counting measures on `ℕ`. -/
theorem not_setwiseLimitOfAntitoneMeasuresIsMeasure : ¬ SetwiseLimitOfAntitoneMeasuresIsMeasure := by
  intro h
  obtain ⟨ν, hν⟩ := h ℕ tailCount tailLimit (fun n => by dsimp [tailCount]; infer_instance)
    (fun _ hA => tailCount_antitone hA) (fun _ hA => tendsto_tailCount hA)
  have huniv : ν Set.univ = ∞ := by
    rw [hν Set.univ MeasurableSet.univ]
    simp [tailLimit, Set.infinite_univ]
  have hsing (k : ℕ) : ν {k} = 0 := by
    rw [hν {k} (MeasurableSet.singleton k)]
    simp [tailLimit]
  have hadd := measure_iUnion (μ := ν) (f := fun k : ℕ => {k})
    (fun i j hij => disjoint_singleton.mpr hij) (fun _ => MeasurableSet.singleton _)
  rw [Set.iUnion_of_singleton] at hadd
  simp only [hsing, tsum_zero] at hadd
  exact ENNReal.top_ne_zero (huniv ▸ hadd)

/-- [kallenberg2021], Lemma 1.14. The factorization equivalence is read literally,
including empty measurable spaces, with `S` encoded by `StandardBorelSpace`. -/
def MeasurableFactorizationWithoutNonempty : Prop :=
  ∀ (Ω S T : Type) [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace S] (f : Ω → S) (g : Ω → T), Measurable f → Measurable g →
    (MeasurableSpace.comap f inferInstance ≤ MeasurableSpace.comap g inferInstance ↔
      ∃ h : T → S, Measurable h ∧ f = h ∘ g)

/-- [kallenberg2021], Lemma 1.14: with `Ω` and `S` empty and `T` nonempty, the induced
sigma-field inclusion holds but there is no function from `T` to `S`. -/
theorem not_measurableFactorizationWithoutNonempty : ¬ MeasurableFactorizationWithoutNonempty := by
  intro h
  let f : Empty → Empty := id
  let g : Empty → Unit := Empty.elim
  have hf : Measurable f := measurable_id
  have hg : Measurable g := measurable_of_countable _
  have hc : MeasurableSpace.comap f inferInstance ≤ MeasurableSpace.comap g inferInstance := by
    have heq : MeasurableSpace.comap f inferInstance =
        MeasurableSpace.comap g inferInstance := by
      ext s
      have hs : s = ∅ := Subsingleton.elim _ _
      subst s
      simp
    rw [heq]
  obtain ⟨hTS, -, -⟩ := (h Empty Empty Unit f g hf hg).mp hc
  exact isEmpty_iff.mp inferInstance (hTS ())

/-- [kallenberg2021], Corollary A3.2 (ii). Finite-dimensional real vector spaces encode
the Euclidean spaces in the claim; separation by a nonzero linear functional is literal. -/
def ConvexSeparationWithoutNonempty : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (M N : Set X), Convex ℝ M → Convex ℝ N → Disjoint M N →
    ∃ f : X →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∃ a : ℝ,
      ((∀ x ∈ M, f x ≤ a) ∧ (∀ y ∈ N, a ≤ f y)) ∨
      ((∀ y ∈ N, f y ≤ a) ∧ (∀ x ∈ M, a ≤ f x))

/-- [kallenberg2021], Corollary A3.2 (ii): the empty set and the whole real line cannot
be separated by a hyperplane determined by a nonzero linear functional. -/
theorem not_convexSeparationWithoutNonempty : ¬ ConvexSeparationWithoutNonempty := by
  intro h
  obtain ⟨f, hf, a, ha | ha⟩ := h ℝ ∅ Set.univ convex_empty convex_univ (by simp)
  · obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! hx
      exact hf (LinearMap.ext hx)
    have hbound : ∀ y : ℝ, a ≤ f y := by
      intro y
      exact ha.2 y (Set.mem_univ y)
    let c : ℝ := (a - 1) / f x
    have hfx : f (c • x) = a - 1 := by
      rw [map_smul, smul_eq_mul]
      dsimp [c]
      field_simp [hx]
    have := hbound (c • x)
    rw [hfx] at this
    linarith
  · obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! hx
      exact hf (LinearMap.ext hx)
    have hbound : ∀ y : ℝ, f y ≤ a := by
      intro y
      exact ha.1 y (Set.mem_univ y)
    let c : ℝ := (a + 1) / f x
    have hfx : f (c • x) = a + 1 := by
      rw [map_smul, smul_eq_mul]
      dsimp [c]
      field_simp [hx]
    have := hbound (c • x)
    rw [hfx] at this
    linarith

/-- The standard coordinate vectors in the real `ℓ²` space on `ℕ`. -/
private noncomputable def coordinate (n : ℕ) : lp (fun _ : ℕ => ℝ) 2 :=
  lp.single 2 n (1 : ℝ)

/-- The algebraic span of the coordinate vectors. -/
private noncomputable def coordinateDomain : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range coordinate)

private lemma single_mem_coordinateDomain (x : lp (fun _ : ℕ => ℝ) 2) (n : ℕ) :
    lp.single 2 n (x n) ∈ coordinateDomain := by
  have h : lp.single 2 n (x n) = x n • coordinate n := by
    rw [coordinate, ← lp.single_smul]
    simp
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

private lemma finite_support_of_mem_coordinateDomain {x : lp (fun _ : ℕ => ℝ) 2}
    (hx : x ∈ coordinateDomain) : (Function.support (x : ℕ → ℝ)).Finite := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      apply (Set.finite_singleton n).subset
      intro k hk
      simp only [Function.mem_support] at hk
      simp only [Set.mem_singleton_iff]
      by_contra hkn
      apply hk
      simp [coordinate, lp.single_apply, hkn]
  | zero =>
      change (Function.support (0 : ℕ → ℝ)).Finite
      simp
  | add x y _ _ hx hy =>
      exact (hx.union hy).subset (Function.support_add _ _)
  | smul c x _ hx =>
      exact hx.subset (Function.support_const_smul_subset c (x : ℕ → ℝ))

private noncomputable def harmonicSequence : lp (fun _ : ℕ => ℝ) 2 := by
  refine ⟨fun n => 1 / (n : ℝ), ?_⟩
  apply memℓp_gen
  convert (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num) using 1
  ext n
  simp

private lemma harmonicSequence_one : harmonicSequence 1 = 1 := by
  norm_num [harmonicSequence]

/-- The zero operator on the dense proper coordinate domain. -/
private noncomputable def denseZeroOperator :
    lp (fun _ : ℕ => ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ => ℝ) 2 where
  domain := coordinateDomain
  toFun := 0

private lemma dense_coordinateDomain : coordinateDomain.topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x).tendsto_sum_nat ?_
  filter_upwards [] with n
  exact Submodule.sum_mem _ fun i _ => single_mem_coordinateDomain x i

private lemma harmonicSequence_not_mem_coordinateDomain :
    harmonicSequence ∉ coordinateDomain := by
  intro h
  have hfin := finite_support_of_mem_coordinateDomain h
  have hinf : (Function.support (harmonicSequence : ℕ → ℝ)).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨a + 1, ?_, Nat.lt_succ_self a⟩
    simp only [Function.mem_support]
    dsimp [harmonicSequence]
    positivity
  exact hinf hfin

/-- Boundedness for a linear operator with a domain, with norms taken in the ambient spaces. -/
def BoundedLinearPMap {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] (A : X →ₗ.[ℝ] Y) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : A.domain, ‖A x‖ ≤ C * ‖(x : X)‖

/-- [kallenberg2021], Lemma A4.11, arbitrary-domain reading. The equivalence is stated
for every linear partial map between Banach spaces, with boundedness on its domain. -/
def BoundedIffClosedGraphOnArbitraryDomain : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]
    (A : X →ₗ.[ℝ] Y), BoundedLinearPMap A ↔ A.IsClosed

/-- [kallenberg2021], Lemma A4.11: the zero operator on the dense proper coordinate span
in `ℓ²(ℕ)` is bounded but its graph is not closed. -/
theorem not_boundedIffClosedGraphOnArbitraryDomain : ¬ BoundedIffClosedGraphOnArbitraryDomain := by
  intro h
  have hbdd : BoundedLinearPMap denseZeroOperator := by
    refine ⟨0, le_rfl, ?_⟩
    intro x
    change ‖(0 : lp (fun _ : ℕ => ℝ) 2)‖ ≤ 0 * ‖(x : lp (fun _ : ℕ => ℝ) 2)‖
    simp
  have hclosed := (h _ _ denseZeroOperator).mp hbdd
  have htend : Tendsto
      (fun n => (∑ i ∈ Finset.range n, lp.single 2 i (harmonicSequence i),
        (0 : lp (fun _ : ℕ => ℝ) 2))) atTop (𝓝 (harmonicSequence, 0)) :=
    (lp.hasSum_single (by norm_num) harmonicSequence).tendsto_sum_nat.prodMk_nhds
      tendsto_const_nhds
  have hmem : (harmonicSequence, (0 : lp (fun _ : ℕ => ℝ) 2)) ∈ closure (denseZeroOperator.graph : Set _) := by
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [] with n
    let x : denseZeroOperator.domain :=
      ⟨∑ i ∈ Finset.range n, lp.single 2 i (harmonicSequence i),
        Submodule.sum_mem _ fun i _ => single_mem_coordinateDomain harmonicSequence i⟩
    simpa [x, denseZeroOperator] using denseZeroOperator.mem_graph x
  have hg : (harmonicSequence, 0) ∈ denseZeroOperator.graph := hclosed.closure_subset hmem
  exact harmonicSequence_not_mem_coordinateDomain (LinearPMap.mem_domain_of_mem_graph hg)

private lemma coordinate_orthonormal : Orthonormal ℝ coordinate := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst j
    simp [coordinate]
  · simp [coordinate, lp.inner_single_left, lp.single_apply, hij]

private lemma coordinate_succ_orthonormal : Orthonormal ℝ (fun n => coordinate (n + 1)) := by
  simpa [Function.comp_def, Nat.succ_eq_add_one] using
    coordinate_orthonormal.comp Nat.succ Nat.succ_injective

/-- The isometric embedding of `ℝ` onto the `(i + 1)`-st coordinate line. -/
private noncomputable def shiftEmbedding (i : ℕ) :
    ℝ →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  LinearIsometry.toSpanSingleton ℝ _ (by
    change ‖lp.single 2 (i + 1) (1 : ℝ)‖ = 1
    rw [lp.norm_single (by norm_num)]
    simp)

private lemma shiftFamily : OrthogonalFamily ℝ (fun _ : ℕ => ℝ) shiftEmbedding := by
  intro i j hij a b
  have hij' : i + 1 ≠ j + 1 := by omega
  have hji' : j + 1 ≠ i + 1 := Ne.symm hij'
  simp [shiftEmbedding, LinearIsometry.toSpanSingleton_apply,
    lp.inner_single_left, lp.single_apply, inner_smul_left, inner_smul_right, hij]

/-- The unilateral shift as a linear isometry. -/
private noncomputable def shiftIsometry :
    lp (fun _ : ℕ => ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  shiftFamily.linearIsometry

/-- The unilateral shift as a bounded operator. -/
private noncomputable def shiftMap :
    lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  shiftIsometry.toContinuousLinearMap

private lemma inner_coordinate_zero_shift (x : lp (fun _ : ℕ => ℝ) 2) :
    ⟪coordinate 0, shiftIsometry x⟫_ℝ = 0 := by
  have hz : ∀ i, innerSL ℝ (coordinate 0) (shiftEmbedding i (x i)) = 0 := by
    intro i
    simp [shiftEmbedding, LinearIsometry.toSpanSingleton_apply, coordinate,
      lp.inner_single_left, lp.single_apply]
  have hs : HasSum (fun _ : ℕ => (0 : ℝ))
      (innerSL ℝ (coordinate 0) (shiftIsometry x)) := by
    convert (innerSL ℝ (coordinate 0)).hasSum (shiftFamily.hasSum_linearIsometry x) using 1
    ext i
    exact (hz i).symm
    rw [shiftIsometry]
  have hi := hs.unique hasSum_zero
  simpa only [innerSL_apply_apply] using hi

/-- [kallenberg2021], Lemma A4.4, equivalence (i) iff (ii). The word “isometry” is read
literally, without an added surjectivity convention. -/
def UnitaryIffIsometryWithoutSurjectivity : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U : H →L[ℝ] H), (U ∈ unitary (H →L[ℝ] H)) ↔ Isometry U

private lemma shift_not_unitary :
    shiftMap ∉ unitary (lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2) := by
  intro hu
  let e := Unitary.linearIsometryEquiv ⟨shiftMap, hu⟩
  obtain ⟨x, hx⟩ := e.surjective (coordinate 0)
  have hx' : shiftIsometry x = coordinate 0 := hx
  have hone : ⟪coordinate 0, coordinate 0⟫_ℝ = 1 := by
    simp [coordinate]
  have hbad : (1 : ℝ) = 0 := by
    calc
      1 = ⟪coordinate 0, coordinate 0⟫_ℝ := hone.symm
      _ = ⟪coordinate 0, shiftIsometry x⟫_ℝ := by rw [hx']
      _ = 0 := inner_coordinate_zero_shift x
  norm_num at hbad

/-- [kallenberg2021], Lemma A4.4 (ii): the unilateral shift on real `ℓ²(ℕ)` is an
isometry but is not unitary, since it has no first coordinate vector in its range. -/
theorem not_unitaryIffIsometryWithoutSurjectivity : ¬ UnitaryIffIsometryWithoutSurjectivity := by
  intro h
  have hisom : Isometry shiftMap := shiftIsometry.isometry
  exact shift_not_unitary ((h _ shiftMap).mpr hisom)

/-- [kallenberg2021], Lemma A4.4, equivalence (i) iff (iii), under the weak reading
that the image of every ONB is an orthonormal system contained in some ONB. -/
def UnitaryIffMapsHilbertBasisIntoHilbertBasis : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U : H →L[ℝ] H), (U ∈ unitary (H →L[ℝ] H)) ↔
      ∀ (ι : Type) (b : HilbertBasis ι ℝ H),
        ∃ (w : Set H) (c : HilbertBasis w ℝ H), Set.range (U ∘ b) ⊆ Set.range c

private lemma shift_onb_image_extends (ι : Type)
    (b : HilbertBasis ι ℝ (lp (fun _ : ℕ => ℝ) 2)) :
    ∃ (w : Set (lp (fun _ : ℕ => ℝ) 2)) (c : HilbertBasis w ℝ (lp (fun _ : ℕ => ℝ) 2)),
      Set.range (shiftMap ∘ b) ⊆ Set.range c := by
  have hv : Orthonormal ℝ (shiftMap ∘ b) := b.orthonormal.comp_linearIsometry shiftIsometry
  obtain ⟨w, c, hw, hc⟩ := hv.toSubtypeRange.exists_hilbertBasis_extension
  refine ⟨w, c, ?_⟩
  rintro x ⟨i, rfl⟩
  have hiw : (shiftMap (b i)) ∈ w := hw ⟨i, rfl⟩
  refine ⟨⟨shiftMap (b i), hiw⟩, ?_⟩
  change c ⟨shiftMap (b i), hiw⟩ = shiftMap (b i)
  rw [hc]

/-- [kallenberg2021], Lemma A4.4 (iii), weak extension reading: the nonunitary shift
satisfies the extension property, since every orthonormal family extends to an ONB. -/
theorem not_unitaryIffMapsHilbertBasisIntoHilbertBasis : ¬ UnitaryIffMapsHilbertBasisIntoHilbertBasis := by
  intro h
  exact shift_not_unitary ((h _ shiftMap).mpr shift_onb_image_extends)

/-- [kallenberg2021], Lemma 1.30 (ii), literal reading, as a proposition: for an invariant measure
`lam` (no σ-finiteness assumed) and σ-finite `μ = f · lam`, `ν = g · lam`, the convolution `μ ∗ ν`
has both displayed section integrals as `lam`-densities. The theorem, with `lam` s-finite, is
`MeasureTheory.Measure.conv_withDensity_eq_withDensity_lintegral_of_sFinite`. -/
def ConvWithDensityWithoutSFinite : Prop :=
  ∀ (G : Type) [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ ν lam : MeasureTheory.Measure G) [MeasureTheory.SigmaFinite μ]
    [MeasureTheory.SigmaFinite ν] [lam.IsAddLeftInvariant] (f g : G → ℝ≥0∞),
    Measurable f → Measurable g → μ = lam.withDensity f → ν = lam.withDensity g →
      (μ ∗ ν = lam.withDensity fun s => ∫⁻ t, f (s - t) * g t ∂lam) ∧
        μ ∗ ν = lam.withDensity fun s => ∫⁻ t, f t * g (s - t) ∂lam

/-- [kallenberg2021], Lemma 1.30 (ii), counterexample to the literal reading: on `ℝ × ℝ`, the
invariant measure summing linear Lebesgue measure over all horizontal and all vertical lines is not
s-finite, and for the indicators of a vertical and a horizontal unit segment both section integrals
vanish while `μ ∗ ν ≠ 0`. -/
theorem not_convWithDensityWithoutSFinite : ¬ ConvWithDensityWithoutSFinite :=
  Kallenberg.Internal.Measure.conv_not_forall_withDensity_eq_lintegral

end Kallenberg
