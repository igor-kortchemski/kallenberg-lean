/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.Groups
public import Kallenberg.Kernel.Disintegration
public import Kallenberg.Measure.Localized

/-! # Auxiliary results for `Kallenberg.Invariance.Weil`

The covering numbers `(f : g)` of the construction preceding [kallenberg2021], Lemma 3.9, are the
infima of the sets `weilCoverSet f g` of total masses of finite coverings of `f` by left translates
of `g`. We prove their basic properties (nonnegativity, existence of coverings, subadditivity,
transitivity, a positive lower bound) and Weil's near super-additivity, following the classical
argument with a ratio `f / h` that is uniformly continuous. -/

@[expose] public section

namespace Kallenberg.Internal.Measure

open scoped NNReal Topology
open Set Filter Function

/-- The set of total masses `∑ k, c k` of the finite coverings `f ≤ ∑ k, c k * g (s k * ·)` of
`f` by left translates of `g` with nonnegative coefficients; its infimum is the covering number
`(f : g)` of the construction preceding [kallenberg2021], Lemma 3.9. -/
def weilCoverSet {G : Type*} [Mul G] (f g : G → ℝ) : Set ℝ :=
  {a : ℝ | ∃ (n : ℕ) (c : Fin n → ℝ≥0) (s : Fin n → G),
      a = ∑ k, (c k : ℝ) ∧ ∀ x, f x ≤ ∑ k, (c k : ℝ) * g (s k * x)}

section Mul

variable {G : Type*} [Mul G]

/-- Elements of the covering set are nonnegative. -/
lemma weilCoverSet_nonneg {f g : G → ℝ} {a : ℝ} (ha : a ∈ weilCoverSet f g) : 0 ≤ a := by
  obtain ⟨n, c, s, rfl, -⟩ := ha
  exact Finset.sum_nonneg fun k _ => NNReal.coe_nonneg (c k)

/-- The covering set is bounded below by `0`. -/
lemma weilCoverSet_bddBelow (f g : G → ℝ) : BddBelow (weilCoverSet f g) :=
  ⟨0, fun _ ha => weilCoverSet_nonneg ha⟩

/-- The covering number is nonnegative. -/
lemma sInf_weilCoverSet_nonneg (f g : G → ℝ) : 0 ≤ sInf (weilCoverSet f g) :=
  Real.sInf_nonneg fun _ ha => weilCoverSet_nonneg ha

/-- The covering number is at most the mass of any covering. -/
lemma sInf_weilCoverSet_le {f g : G → ℝ} {a : ℝ} (ha : a ∈ weilCoverSet f g) :
    sInf (weilCoverSet f g) ≤ a :=
  csInf_le (weilCoverSet_bddBelow f g) ha

/-- Coverings indexed by an arbitrary finite type give elements of the covering set. -/
lemma sum_mem_weilCoverSet {ι : Type*} [Fintype ι] {f g : G → ℝ} (c : ι → ℝ≥0) (s : ι → G)
    (h : ∀ x, f x ≤ ∑ i, (c i : ℝ) * g (s i * x)) :
    ∑ i, (c i : ℝ) ∈ weilCoverSet f g := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, c ∘ e, s ∘ e, ?_, fun x => ?_⟩
  · exact (Equiv.sum_comp e (fun i => (c i : ℝ))).symm
  · exact (h x).trans_eq (Equiv.sum_comp e (fun i => (c i : ℝ) * g (s i * x))).symm

/-- A lower bound for covering numbers: if `g ≤ M` with `M > 0`, every covering of `f` has mass
at least `f x₀ / M`. -/
lemma div_le_sInf_weilCoverSet {f g : G → ℝ} {M : ℝ} (hM : 0 < M) (hgM : ∀ x, g x ≤ M)
    (x₀ : G) (hne : (weilCoverSet f g).Nonempty) :
    f x₀ / M ≤ sInf (weilCoverSet f g) := by
  refine le_csInf hne ?_
  rintro _ ⟨n, c, s, rfl, hc⟩
  rw [div_le_iff₀ hM]
  calc f x₀ ≤ ∑ k, (c k : ℝ) * g (s k * x₀) := hc x₀
    _ ≤ ∑ k, (c k : ℝ) * M :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hgM _) (NNReal.coe_nonneg _)
    _ = (∑ k, (c k : ℝ)) * M := (Finset.sum_mul ..).symm

/-- Subadditivity and positive homogeneity of covering numbers: if `f ≤ a f₁ + b f₂` with
`a, b ≥ 0`, then `(f : g) ≤ a (f₁ : g) + b (f₂ : g)`. -/
lemma sInf_weilCoverSet_le_add {f f₁ f₂ g : G → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ x, f x ≤ a * f₁ x + b * f₂ x)
    (h₁ : (weilCoverSet f₁ g).Nonempty) (h₂ : (weilCoverSet f₂ g).Nonempty) :
    sInf (weilCoverSet f g) ≤
      a * sInf (weilCoverSet f₁ g) + b * sInf (weilCoverSet f₂ g) := by
  have key : ∀ A₁ ∈ weilCoverSet f₁ g, ∀ A₂ ∈ weilCoverSet f₂ g,
      sInf (weilCoverSet f g) ≤ a * A₁ + b * A₂ := by
    rintro _ ⟨n₁, c₁, s₁, rfl, hc₁⟩ _ ⟨n₂, c₂, s₂, rfl, hc₂⟩
    let c : Fin n₁ ⊕ Fin n₂ → ℝ≥0 :=
      Sum.elim (fun k => a.toNNReal * c₁ k) (fun k => b.toNNReal * c₂ k)
    let s : Fin n₁ ⊕ Fin n₂ → G := Sum.elim s₁ s₂
    have hmem := sum_mem_weilCoverSet (f := f) (g := g) c s (fun x => by
      rw [Fintype.sum_sum_type]
      simp only [c, s, Sum.elim_inl, Sum.elim_inr, NNReal.coe_mul, Real.coe_toNNReal a ha,
        Real.coe_toNNReal b hb]
      calc f x ≤ a * f₁ x + b * f₂ x := hf x
        _ ≤ a * ∑ k, (c₁ k : ℝ) * g (s₁ k * x) + b * ∑ k, (c₂ k : ℝ) * g (s₂ k * x) :=
          add_le_add (mul_le_mul_of_nonneg_left (hc₁ x) ha)
            (mul_le_mul_of_nonneg_left (hc₂ x) hb)
        _ = _ := by rw [Finset.mul_sum, Finset.mul_sum]; simp only [mul_assoc])
    refine (sInf_weilCoverSet_le hmem).trans_eq ?_
    rw [Fintype.sum_sum_type]
    simp only [c, Sum.elim_inl, Sum.elim_inr, NNReal.coe_mul, Real.coe_toNNReal a ha,
      Real.coe_toNNReal b hb, Finset.mul_sum]
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hη' : 0 < η / (a + b + 1) := div_pos hη (by linarith)
  obtain ⟨A₁, hA₁, hA₁lt⟩ := Real.lt_sInf_add_pos h₁ hη'
  obtain ⟨A₂, hA₂, hA₂lt⟩ := Real.lt_sInf_add_pos h₂ hη'
  have hab : (a + b) * (η / (a + b + 1)) ≤ η := by
    calc (a + b) * (η / (a + b + 1)) ≤ (a + b + 1) * (η / (a + b + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hη'.le
      _ = η := mul_div_cancel₀ _ (by linarith)
  calc sInf (weilCoverSet f g) ≤ a * A₁ + b * A₂ := key A₁ hA₁ A₂ hA₂
    _ ≤ a * (sInf (weilCoverSet f₁ g) + η / (a + b + 1)) +
          b * (sInf (weilCoverSet f₂ g) + η / (a + b + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA₁lt.le ha) (mul_le_mul_of_nonneg_left hA₂lt.le hb)
    _ = a * sInf (weilCoverSet f₁ g) + b * sInf (weilCoverSet f₂ g) +
          (a + b) * (η / (a + b + 1)) := by ring
    _ ≤ _ := by linarith

end Mul

/-- Transitivity of covering numbers: `(f : g) ≤ (f : k) (k : g)`. -/
lemma sInf_weilCoverSet_le_mul {G : Type*} [Group G] {f k g : G → ℝ}
    (h₁ : (weilCoverSet f k).Nonempty) (h₂ : (weilCoverSet k g).Nonempty) :
    sInf (weilCoverSet f g) ≤ sInf (weilCoverSet f k) * sInf (weilCoverSet k g) := by
  have key : ∀ A ∈ weilCoverSet f k, ∀ B ∈ weilCoverSet k g,
      sInf (weilCoverSet f g) ≤ A * B := by
    rintro _ ⟨n, a, t, rfl, ha⟩ _ ⟨m, b, s, rfl, hb⟩
    have hmem := sum_mem_weilCoverSet (f := f) (g := g)
      (fun p : Fin n × Fin m => a p.1 * b p.2) (fun p => s p.2 * t p.1) (fun x => by
        simp only [Fintype.sum_prod_type]
        refine (ha x).trans (Finset.sum_le_sum fun j _ => ?_)
        calc (a j : ℝ) * k (t j * x) ≤ (a j : ℝ) * ∑ l, (b l : ℝ) * g (s l * (t j * x)) :=
              mul_le_mul_of_nonneg_left (hb _) (NNReal.coe_nonneg _)
          _ = ∑ l, ((a j * b l : ℝ≥0) : ℝ) * g (s l * t j * x) := by
              rw [Finset.mul_sum]; simp only [NNReal.coe_mul, mul_assoc])
    refine (sInf_weilCoverSet_le hmem).trans_eq ?_
    simp only [Fintype.sum_prod_type, Finset.sum_mul_sum, NNReal.coe_mul]
  have hI₁ := sInf_weilCoverSet_nonneg f k
  have hI₂ := sInf_weilCoverSet_nonneg k g
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨η', hη'pos, hη'1, hη'η⟩ : ∃ η' : ℝ, 0 < η' ∧ η' ≤ 1 ∧
      η' * (sInf (weilCoverSet f k) + sInf (weilCoverSet k g) + 1) ≤ η := by
    refine ⟨min 1 (η / (sInf (weilCoverSet f k) + sInf (weilCoverSet k g) + 1)),
      lt_min one_pos (div_pos hη (by linarith)), min_le_left _ _, ?_⟩
    calc min 1 (η / (sInf (weilCoverSet f k) + sInf (weilCoverSet k g) + 1)) *
          (sInf (weilCoverSet f k) + sInf (weilCoverSet k g) + 1)
        ≤ η / (sInf (weilCoverSet f k) + sInf (weilCoverSet k g) + 1) *
          (sInf (weilCoverSet f k) + sInf (weilCoverSet k g) + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = η := div_mul_cancel₀ _ (by linarith)
  obtain ⟨A, hA, hAlt⟩ := Real.lt_sInf_add_pos h₁ hη'pos
  obtain ⟨B, hB, hBlt⟩ := Real.lt_sInf_add_pos h₂ hη'pos
  have hA0 := weilCoverSet_nonneg hA
  have hB0 := weilCoverSet_nonneg hB
  have hη'' : η' * (sInf (weilCoverSet f k) + sInf (weilCoverSet k g) + η') ≤
      η' * (sInf (weilCoverSet f k) + sInf (weilCoverSet k g) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hη'pos.le
  calc sInf (weilCoverSet f g) ≤ A * B := key A hA B hB
    _ ≤ (sInf (weilCoverSet f k) + η') * (sInf (weilCoverSet k g) + η') :=
        mul_le_mul hAlt.le hBlt.le hB0 (by linarith)
    _ = sInf (weilCoverSet f k) * sInf (weilCoverSet k g) +
          η' * (sInf (weilCoverSet f k) + sInf (weilCoverSet k g) + η') := by ring
    _ ≤ _ := by linarith

/-- Existence of coverings: a continuous compactly supported `f` is covered by finitely many
left translates of a continuous nonnegative `g ≠ 0` on a topological group. -/
lemma weilCoverSet_nonempty {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {f g : G → ℝ} (hfc : Continuous f) (hfs : HasCompactSupport f) (hgc : Continuous g)
    (hgnn : ∀ x, 0 ≤ g x) (hg : g ≠ 0) : (weilCoverSet f g).Nonempty := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, g x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (funext h)
  have hpos : 0 < g x₀ := lt_of_le_of_ne (hgnn x₀) (Ne.symm hx₀)
  obtain ⟨C, hC⟩ := hfc.bounded_above_of_compact_support hfs
  let U : G → Set G := fun t => (fun x => t * x) ⁻¹' {y | g x₀ / 2 < g y}
  have hUo : ∀ t, IsOpen (U t) := fun t =>
    (isOpen_lt continuous_const hgc).preimage
      (continuous_const.mul continuous_id : Continuous fun x : G => t * x)
  have hcov : tsupport f ⊆ ⋃ t, U t := fun z _ => mem_iUnion.2 ⟨x₀ * z⁻¹, by
    show g x₀ / 2 < g (x₀ * z⁻¹ * z)
    rw [inv_mul_cancel_right]
    linarith⟩
  obtain ⟨T, hT⟩ := hfs.isCompact.elim_finite_subcover U hUo hcov
  have hM : 0 ≤ max C 0 := le_max_right _ _
  have hc : 0 ≤ 2 * max C 0 / g x₀ := div_nonneg (mul_nonneg zero_le_two hM) hpos.le
  refine ⟨_, sum_mem_weilCoverSet (ι := {x // x ∈ T}) (fun _ => (2 * max C 0 / g x₀).toNNReal)
    (fun t => (t : G)) fun x => ?_⟩
  simp only [Real.coe_toNNReal _ hc]
  have hnn : ∀ i : {x // x ∈ T}, 0 ≤ 2 * max C 0 / g x₀ * g ((i : G) * x) :=
    fun i => mul_nonneg hc (hgnn _)
  by_cases hx : x ∈ tsupport f
  · obtain ⟨t, htT, hxt⟩ := mem_iUnion₂.1 (hT hx)
    have h2 : g x₀ / 2 < g (t * x) := hxt
    have h1 : f x ≤ max C 0 := by
      have := hC x
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    have hle : f x ≤ (2 * max C 0 / g x₀) * g (t * x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      nlinarith
    refine hle.trans ?_
    exact Finset.single_le_sum
      (f := fun i : {x // x ∈ T} => 2 * max C 0 / g x₀ * g ((i : G) * x))
      (fun i _ => hnn i) (Finset.mem_univ ⟨t, htT⟩)
  · rw [image_eq_zero_of_notMem_tsupport hx]
    exact Finset.sum_nonneg fun i _ => hnn i

/-- One step of Weil's argument: a covering of `h` by left translates of `g` transfers to any
`f ≤ h q`, with coefficients `c k (q (s k)⁻¹ + δ)`, when `q ≥ 0` grows by at most `δ` under right
multiplication by points where `g` does not vanish. -/
lemma sum_mem_weilCoverSet_of_oscillation {G : Type*} [Group G] {f h q g : G → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hq0 : ∀ x, 0 ≤ q x) (hg0 : ∀ x, 0 ≤ g x)
    (hq : ∀ y u, g u ≠ 0 → q (y * u) ≤ q y + δ) (hf : ∀ x, f x ≤ h x * q x)
    {n : ℕ} (c : Fin n → ℝ≥0) (s : Fin n → G)
    (hc : ∀ x, h x ≤ ∑ k, (c k : ℝ) * g (s k * x)) :
    ∑ k, (c k : ℝ) * (q (s k)⁻¹ + δ) ∈ weilCoverSet f g := by
  have hnn : ∀ k, 0 ≤ (c k : ℝ) * (q (s k)⁻¹ + δ) := fun k =>
    mul_nonneg (NNReal.coe_nonneg _) (add_nonneg (hq0 _) hδ)
  have hnn' : ∀ k, (((c k : ℝ) * (q (s k)⁻¹ + δ)).toNNReal : ℝ) = (c k : ℝ) * (q (s k)⁻¹ + δ) :=
    fun k => Real.coe_toNNReal _ (hnn k)
  have hsum : ∑ k, (((c k : ℝ) * (q (s k)⁻¹ + δ)).toNNReal : ℝ) =
      ∑ k, (c k : ℝ) * (q (s k)⁻¹ + δ) :=
    Finset.sum_congr rfl fun k _ => hnn' k
  rw [← hsum]
  refine sum_mem_weilCoverSet (f := f) (g := g)
    (fun k => ((c k : ℝ) * (q (s k)⁻¹ + δ)).toNNReal) s (fun x => ?_)
  simp only [hnn']
  calc f x ≤ h x * q x := hf x
    _ ≤ (∑ k, (c k : ℝ) * g (s k * x)) * q x := mul_le_mul_of_nonneg_right (hc x) (hq0 x)
    _ = ∑ k, (c k : ℝ) * g (s k * x) * q x := Finset.sum_mul ..
    _ ≤ ∑ k, (c k : ℝ) * (q (s k)⁻¹ + δ) * g (s k * x) := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : g (s k * x) = 0
        · simp [hk]
        · have h1 : q x ≤ q (s k)⁻¹ + δ := by
            have := hq (s k)⁻¹ (s k * x) hk
            rwa [inv_mul_cancel_left] at this
          calc (c k : ℝ) * g (s k * x) * q x ≤ (c k : ℝ) * g (s k * x) * (q (s k)⁻¹ + δ) :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg (NNReal.coe_nonneg _) (hg0 _))
            _ = _ := by ring

/-- A continuous compactly supported real function on a topological group is uniformly
continuous for right multiplication: `h (y * u)` is `δ`-close to `h y` for all `y` once `u` is
close to `1`. -/
lemma exists_nhds_one_dist_mul_lt {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {h : G → ℝ} (hc : Continuous h) (hs : HasCompactSupport h) {δ : ℝ}
    (hδ : 0 < δ) : ∃ V ∈ 𝓝 (1 : G), ∀ y, ∀ u ∈ V, dist (h y) (h (y * u)) < δ := by
  let _ := IsTopologicalGroup.leftUniformSpace G
  have hU : uniformity G = comap (fun x : G × G => x.1⁻¹ * x.2) (𝓝 1) := rfl
  have huc : UniformContinuous h := hs.uniformContinuous_of_continuous hc
  have hmem := huc (Metric.dist_mem_uniformity hδ)
  rw [Filter.mem_map, hU, Filter.mem_comap] at hmem
  obtain ⟨V, hV, hVsub⟩ := hmem
  refine ⟨V, hV, fun y u hu => ?_⟩
  have : (y, y * u) ∈ (fun x : G × G => x.1⁻¹ * x.2) ⁻¹' V := by
    simpa only [mem_preimage, inv_mul_cancel_left] using hu
  exact hVsub this

/-- A quotient `f / h` of continuous real functions is continuous when `h` does not vanish on
the closed support of `f`. -/
lemma continuous_div_of_ne_zero_on_tsupport {X : Type*} [TopologicalSpace X] {f h : X → ℝ}
    (hf : Continuous f) (hh : Continuous h) (hne : ∀ x ∈ tsupport f, h x ≠ 0) :
    Continuous (f / h) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ tsupport f
  · exact hf.continuousAt.div hh.continuousAt (hne x hx)
  · have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] f / h := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
    exact continuousAt_const.congr hev

/-- Basic facts on a ratio `φ / h` with `0 ≤ φ ≤ h`: it is nonnegative and `φ ≤ h (φ / h)`. -/
lemma div_nonneg_and_le_mul_div {X : Type*} {φ h : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hφh : ∀ x, φ x ≤ h x) (x : X) : 0 ≤ (φ / h) x ∧ φ x ≤ h x * (φ / h) x := by
  have hh0 : 0 ≤ h x := (hφ0 x).trans (hφh x)
  refine ⟨div_nonneg (hφ0 x) hh0, ?_⟩
  by_cases hx : h x = 0
  · have := hφh x
    rw [hx] at this ⊢
    simpa using this
  · rw [Pi.div_apply, mul_div_cancel₀ _ hx]

/-- Two ratios `φ / h` and `ψ / h` with `0 ≤ φ, ψ` and `φ + ψ ≤ h` add up to at most `1`. -/
lemma div_add_div_le_one_of_add_le {X : Type*} {φ ψ h : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hle : ∀ x, φ x + ψ x ≤ h x) (x : X) :
    (φ / h) x + (ψ / h) x ≤ 1 := by
  rw [Pi.div_apply, Pi.div_apply, ← add_div]
  by_cases hx : h x = 0
  · simp [hx]
  · have hh0 : 0 ≤ h x := (add_nonneg (hφ0 x) (hψ0 x)).trans (hle x)
    rw [div_le_one (lt_of_le_of_ne hh0 (Ne.symm hx))]
    exact hle x

/-- Oscillation bound from a closeness neighbourhood: if `q y` and `q (y * u)` are `δ`-close for
`u ∈ V` and `g` vanishes off `V`, then `q (y * u) ≤ q y + δ` whenever `g u ≠ 0`. -/
lemma le_add_of_dist_mul_lt {G : Type*} [Mul G] {q g : G → ℝ} {V : Set G} {δ : ℝ}
    (hV : ∀ y, ∀ u ∈ V, dist (q y) (q (y * u)) < δ) (hgV : ∀ u, g u ≠ 0 → u ∈ V) :
    ∀ y u, g u ≠ 0 → q (y * u) ≤ q y + δ := by
  intro y u hu
  have := hV y u (hgV u hu)
  rw [Real.dist_eq] at this
  linarith [(abs_sub_lt_iff.1 this).2]

/-- Covering numbers of a continuous compactly supported function with a positive value, by a
continuous compactly supported `g ≥ 0` with `g ≠ 0`, are positive. -/
lemma sInf_weilCoverSet_pos {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {f g : G → ℝ} (hfc : Continuous f) (hfs : HasCompactSupport f) {x₀ : G} (hx₀ : 0 < f x₀)
    (hgc : Continuous g) (hgs : HasCompactSupport g) (hgnn : ∀ x, 0 ≤ g x) (hg : g ≠ 0) :
    0 < sInf (weilCoverSet f g) := by
  obtain ⟨x₁, hx₁⟩ := hgc.exists_forall_ge_of_hasCompactSupport hgs
  have hgx₁ : 0 < g x₁ := by
    obtain ⟨y, hy⟩ : ∃ y, g y ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hg (funext hcon)
    exact (lt_of_le_of_ne (hgnn y) (Ne.symm hy)).trans_le (hx₁ y)
  exact (div_pos hx₀ hgx₁).trans_le
    (div_le_sInf_weilCoverSet hgx₁ hx₁ x₀ (weilCoverSet_nonempty hfc hfs hgc hgnn hg))

/-- Weil's transfer step: if `f ≤ h q` and `f' ≤ h q'` with `q + q' ≤ 1`, where `q, q' ≥ 0` grow
by at most `δ` under right multiplication by points where `g ≠ 0`, then
`(f : g) + (f' : g) ≤ (1 + 2 δ) (h : g)`. -/
lemma sInf_weilCoverSet_add_le_mul {G : Type*} [Group G] {f f' h q q' g : G → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hq0 : ∀ x, 0 ≤ q x) (hq'0 : ∀ x, 0 ≤ q' x) (hg0 : ∀ x, 0 ≤ g x)
    (hq : ∀ y u, g u ≠ 0 → q (y * u) ≤ q y + δ)
    (hq' : ∀ y u, g u ≠ 0 → q' (y * u) ≤ q' y + δ)
    (hf : ∀ x, f x ≤ h x * q x) (hf' : ∀ x, f' x ≤ h x * q' x) (hsum : ∀ x, q x + q' x ≤ 1)
    (hne : (weilCoverSet h g).Nonempty) :
    sInf (weilCoverSet f g) + sInf (weilCoverSet f' g) ≤
      (1 + 2 * δ) * sInf (weilCoverSet h g) := by
  have h12 : 0 < 1 + 2 * δ := by linarith
  have : (sInf (weilCoverSet f g) + sInf (weilCoverSet f' g)) / (1 + 2 * δ) ≤
      sInf (weilCoverSet h g) := by
    refine le_csInf hne ?_
    rintro _ ⟨n, c, s, rfl, hc⟩
    rw [div_le_iff₀ h12]
    have h1 := sInf_weilCoverSet_le
      (sum_mem_weilCoverSet_of_oscillation hδ hq0 hg0 hq hf c s hc)
    have h2 := sInf_weilCoverSet_le
      (sum_mem_weilCoverSet_of_oscillation hδ hq'0 hg0 hq' hf' c s hc)
    have h3 : ∑ k, (c k : ℝ) * (q (s k)⁻¹ + δ) + ∑ k, (c k : ℝ) * (q' (s k)⁻¹ + δ) ≤
        (∑ k, (c k : ℝ)) * (1 + 2 * δ) := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      have := mul_le_mul_of_nonneg_left (hsum (s k)⁻¹) (NNReal.coe_nonneg (c k))
      linarith
    linarith
  have := (div_le_iff₀ h12).1 this
  linarith

/-- The arithmetic conclusion of Weil's argument: combining the transfer step, subadditivity and
transitivity bounds of covering numbers into the normalized inequality. -/
lemma weil_arith {If If' IF Ih Iw D P Q δ ε : ℝ} (hδpos : 0 < δ) (hδ1 : δ ≤ 1)
    (hδε : δ * (2 * P + 3 * Q + 1) ≤ ε) (hD : 0 < D)
    (hA : If + If' ≤ (1 + 2 * δ) * Ih) (hB : Ih ≤ 1 * IF + δ * Iw)
    (hCF : IF ≤ P * D) (hCw : Iw ≤ Q * D) (hIw0 : 0 ≤ Iw) :
    If / D + If' / D ≤ IF / D + ε := by
  have e1 : (1 + 2 * δ) * Ih ≤ (1 + 2 * δ) * (IF + δ * Iw) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e2 : 2 * δ * IF ≤ 2 * δ * (P * D) := mul_le_mul_of_nonneg_left hCF (by linarith)
  have e3 : (1 + 2 * δ) * δ * Iw ≤ 3 * δ * (Q * D) := by
    calc (1 + 2 * δ) * δ * Iw ≤ 3 * δ * Iw := mul_le_mul_of_nonneg_right (by nlinarith) hIw0
      _ ≤ 3 * δ * (Q * D) := mul_le_mul_of_nonneg_left hCw (by linarith)
  have e4 : δ * (2 * P + 3 * Q + 1) * D ≤ ε * D := mul_le_mul_of_nonneg_right hδε hD.le
  have e5 := mul_nonneg hδpos.le hD.le
  have hmain : If + If' ≤ IF + ε * D := by linarith
  rw [← add_div, div_le_iff₀ hD, add_mul, div_mul_cancel₀ _ hD.ne']
  linarith

/-- The `g`-independent part of Weil's construction: with `w ≥ 0` equal to `1` on the closed
support of `f + f'` and `δ > 0`, the function `h = f + f' + δ w` dominates `f + f'`, and the
ratios `f / h`, `f' / h` vary by less than `δ` under right multiplication by a neighbourhood `V`
of `1`. -/
lemma exists_weil_ratio {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {f f' w : G → ℝ} (hfc : Continuous f) (hf'c : Continuous f') (hfs : HasCompactSupport f)
    (hf's : HasCompactSupport f') (hfnonneg : ∀ x, 0 ≤ f x) (hf'nonneg : ∀ x, 0 ≤ f' x)
    (hwc : Continuous w) (hws : HasCompactSupport w) (hwnn : ∀ x, 0 ≤ w x)
    (hw1 : ∀ x ∈ tsupport (f + f'), w x = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : G → ℝ, Continuous h ∧ HasCompactSupport h ∧
      (∀ x, h x ≤ 1 * (f + f') x + δ * w x) ∧ (∀ x, f x + f' x ≤ h x) ∧
      ∃ V ∈ 𝓝 (1 : G), (∀ y, ∀ u ∈ V, dist ((f / h) y) ((f / h) (y * u)) < δ) ∧
        (∀ y, ∀ u ∈ V, dist ((f' / h) y) ((f' / h) (y * u)) < δ) := by
  obtain ⟨h, hhdef⟩ : ∃ h : G → ℝ, h = (f + f') + (fun _ => δ) * w := ⟨_, rfl⟩
  have hhx : ∀ x, h x = f x + f' x + δ * w x := fun x => by rw [hhdef]; rfl
  have hhc : Continuous h := by rw [hhdef]; exact (hfc.add hf'c).add (continuous_const.mul hwc)
  have hhs : HasCompactSupport h := by rw [hhdef]; exact (hfs.add hf's).add hws.mul_left
  have hhF : ∀ x, f x + f' x ≤ h x := fun x => by
    rw [hhx]
    exact le_add_of_nonneg_right (mul_nonneg hδ.le (hwnn x))
  have hhpos : ∀ x ∈ tsupport (f + f'), h x ≠ 0 := fun x hx => by
    rw [hhx, hw1 x hx, mul_one]
    exact (add_pos_of_nonneg_of_pos (add_nonneg (hfnonneg x) (hf'nonneg x)) hδ).ne'
  have hsub : ∀ φ : G → ℝ, (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ f x + f' x) →
      tsupport φ ⊆ tsupport (f + f') := by
    intro φ hφ0 hφF
    refine closure_mono fun x hx => ?_
    have : 0 < φ x := lt_of_le_of_ne (hφ0 x) (Ne.symm (Function.mem_support.1 hx))
    exact Function.mem_support.2 (this.trans_le (hφF x)).ne'
  have hq₁c : Continuous (f / h) := continuous_div_of_ne_zero_on_tsupport hfc hhc
    fun x hx => hhpos x (hsub f hfnonneg (fun x => le_add_of_nonneg_right (hf'nonneg x)) hx)
  have hq₂c : Continuous (f' / h) := continuous_div_of_ne_zero_on_tsupport hf'c hhc
    fun x hx => hhpos x (hsub f' hf'nonneg (fun x => le_add_of_nonneg_left (hfnonneg x)) hx)
  have hq₁s : HasCompactSupport (f / h) := by rw [div_eq_mul_inv]; exact hfs.mul_right
  have hq₂s : HasCompactSupport (f' / h) := by rw [div_eq_mul_inv]; exact hf's.mul_right
  obtain ⟨V₁, hV₁, hV₁d⟩ := exists_nhds_one_dist_mul_lt hq₁c hq₁s hδ
  obtain ⟨V₂, hV₂, hV₂d⟩ := exists_nhds_one_dist_mul_lt hq₂c hq₂s hδ
  refine ⟨h, hhc, hhs, fun x => ?_, hhF, V₁ ∩ V₂, inter_mem hV₁ hV₂,
    fun y u hu => hV₁d y u hu.1, fun y u hu => hV₂d y u hu.2⟩
  rw [hhx, Pi.add_apply, one_mul]

/-- Choice of the accuracy parameter in Weil's argument. -/
lemma exists_weil_delta {P Q ε : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * (2 * P + 3 * Q + 1) ≤ ε := by
  refine ⟨min 1 (ε / (2 * P + 3 * Q + 1)), lt_min one_pos (div_pos hε (by linarith)),
    min_le_left _ _, ?_⟩
  calc min 1 (ε / (2 * P + 3 * Q + 1)) * (2 * P + 3 * Q + 1)
      ≤ ε / (2 * P + 3 * Q + 1) * (2 * P + 3 * Q + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    _ = ε := div_mul_cancel₀ _ (by linarith)

/-- The `g`-dependent part of Weil's argument: for a continuous compactly supported `g ≥ 0`,
`g ≠ 0`, vanishing off the neighbourhood `V` supplied by `exists_weil_ratio`, the normalized
covering numbers are `ε`-super-additive. -/
lemma weil_bound {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {f₀ f f' w h g : G → ℝ} {V : Set G} {x₀ : G} {P Q δ ε : ℝ}
    (hf₀c : Continuous f₀) (hf₀s : HasCompactSupport f₀) (hf₀nonneg : ∀ x, 0 ≤ f₀ x)
    (hf₀ne : f₀ ≠ 0) (hx₀ : 0 < f₀ x₀)
    (hfnonneg : ∀ x, 0 ≤ f x) (hf'nonneg : ∀ x, 0 ≤ f' x)
    (hFc : Continuous (f + f')) (hFs : HasCompactSupport (f + f'))
    (hwc : Continuous w) (hws : HasCompactSupport w)
    (hPle : sInf (weilCoverSet (f + f') f₀) ≤ P) (hQle : sInf (weilCoverSet w f₀) ≤ Q)
    (hδpos : 0 < δ) (hδ1 : δ ≤ 1) (hδε : δ * (2 * P + 3 * Q + 1) ≤ ε)
    (hhc : Continuous h) (hhs : HasCompactSupport h)
    (hhle : ∀ x, h x ≤ 1 * (f + f') x + δ * w x) (hhF : ∀ x, f x + f' x ≤ h x)
    (hV₁d : ∀ y, ∀ u ∈ V, dist ((f / h) y) ((f / h) (y * u)) < δ)
    (hV₂d : ∀ y, ∀ u ∈ V, dist ((f' / h) y) ((f' / h) (y * u)) < δ)
    (hgc : Continuous g) (hgs : HasCompactSupport g) (hgnn : ∀ x, 0 ≤ g x) (hg : g ≠ 0)
    (hU : ∀ u, g u ≠ 0 → u ∈ V) :
    sInf (weilCoverSet f g) / sInf (weilCoverSet f₀ g) +
        sInf (weilCoverSet f' g) / sInf (weilCoverSet f₀ g) ≤
      sInf (weilCoverSet (f + f') g) / sInf (weilCoverSet f₀ g) + ε := by
  have hfh : ∀ x, f x ≤ h x := fun x => (le_add_of_nonneg_right (hf'nonneg x)).trans (hhF x)
  have hf'h : ∀ x, f' x ≤ h x := fun x => (le_add_of_nonneg_left (hfnonneg x)).trans (hhF x)
  have hne : ∀ φ : G → ℝ, Continuous φ → HasCompactSupport φ → (weilCoverSet φ g).Nonempty :=
    fun φ hφc hφs => weilCoverSet_nonempty hφc hφs hgc hgnn hg
  have hDne := hne f₀ hf₀c hf₀s
  have hD : 0 < sInf (weilCoverSet f₀ g) := sInf_weilCoverSet_pos hf₀c hf₀s hx₀ hgc hgs hgnn hg
  -- Step A: transfer coverings of `h` to coverings of `f` and `f'`.
  have hq₁ : ∀ x, 0 ≤ (f / h) x ∧ f x ≤ h x * (f / h) x :=
    div_nonneg_and_le_mul_div hfnonneg hfh
  have hq₂ : ∀ x, 0 ≤ (f' / h) x ∧ f' x ≤ h x * (f' / h) x :=
    div_nonneg_and_le_mul_div hf'nonneg hf'h
  have hosc₁ : ∀ y u, g u ≠ 0 → (f / h) (y * u) ≤ (f / h) y + δ :=
    le_add_of_dist_mul_lt hV₁d hU
  have hosc₂ : ∀ y u, g u ≠ 0 → (f' / h) (y * u) ≤ (f' / h) y + δ :=
    le_add_of_dist_mul_lt hV₂d hU
  have hsum : ∀ x, (f / h) x + (f' / h) x ≤ 1 :=
    div_add_div_le_one_of_add_le hfnonneg hf'nonneg hhF
  have hA : sInf (weilCoverSet f g) + sInf (weilCoverSet f' g) ≤
      (1 + 2 * δ) * sInf (weilCoverSet h g) :=
    sInf_weilCoverSet_add_le_mul (f := f) (f' := f') (h := h) (q := f / h) (q' := f' / h)
      (g := g) hδpos.le (fun x => (hq₁ x).1) (fun x => (hq₂ x).1) hgnn hosc₁ hosc₂
      (fun x => (hq₁ x).2) (fun x => (hq₂ x).2) hsum (hne h hhc hhs)
  -- Step B: subadditivity.
  have hB : sInf (weilCoverSet h g) ≤
      1 * sInf (weilCoverSet (f + f') g) + δ * sInf (weilCoverSet w g) :=
    sInf_weilCoverSet_le_add (f₁ := f + f') (f₂ := w) (a := 1) (b := δ) zero_le_one hδpos.le
      hhle (hne _ hFc hFs) (hne _ hwc hws)
  -- Step C: transitivity through `f₀`, and the arithmetic conclusion.
  have hCF : sInf (weilCoverSet (f + f') g) ≤ P * sInf (weilCoverSet f₀ g) :=
    (sInf_weilCoverSet_le_mul (weilCoverSet_nonempty hFc hFs hf₀c hf₀nonneg hf₀ne) hDne).trans
      (mul_le_mul_of_nonneg_right hPle hD.le)
  have hCw : sInf (weilCoverSet w g) ≤ Q * sInf (weilCoverSet f₀ g) :=
    (sInf_weilCoverSet_le_mul (weilCoverSet_nonempty hwc hws hf₀c hf₀nonneg hf₀ne) hDne).trans
      (mul_le_mul_of_nonneg_right hQle hD.le)
  exact weil_arith hδpos hδ1 hδε hD hA hB hCF hCw (sInf_weilCoverSet_nonneg w g)

/-- Weil's near super-additivity of normalized covering numbers ([kallenberg2021], Lemma 3.9),
stated with the covering sets `weilCoverSet`: for every `ε > 0` there is a nonempty open set `U`
such that `(f : g)/(f₀ : g) + (f' : g)/(f₀ : g) ≤ (f + f' : g)/(f₀ : g) + ε` whenever `g ≠ 0` is
continuous, nonnegative and supported in `U`. -/
theorem exists_weil_superadditive {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (f₀ : G → ℝ) (hf₀c : Continuous f₀) (hf₀s : HasCompactSupport f₀)
    (hf₀nonneg : ∀ x, 0 ≤ f₀ x) (hf₀ne : f₀ ≠ 0)
    (f f' : G → ℝ) (hfc : Continuous f) (hf'c : Continuous f')
    (hfs : HasCompactSupport f) (hf's : HasCompactSupport f')
    (hfnonneg : ∀ x, 0 ≤ f x) (hf'nonneg : ∀ x, 0 ≤ f' x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧ ∀ g : G → ℝ,
      Continuous g → HasCompactSupport g → (∀ x, 0 ≤ g x) → g ≠ 0 → tsupport g ⊆ U →
      sInf (weilCoverSet f g) / sInf (weilCoverSet f₀ g) +
          sInf (weilCoverSet f' g) / sInf (weilCoverSet f₀ g) ≤
        sInf (weilCoverSet (f + f') g) / sInf (weilCoverSet f₀ g) + ε := by
  have hFc : Continuous (f + f') := hfc.add hf'c
  have hFs : HasCompactSupport (f + f') := hfs.add hf's
  obtain ⟨w, hw1, -, hws, hw01⟩ := exists_continuous_one_zero_of_isCompact hFs.isCompact
    isClosed_empty (disjoint_empty _)
  have hwnn : ∀ x, 0 ≤ w x := fun x => (hw01 x).1
  clear hw01
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, 0 < f₀ x₀ := by
    by_contra hcon
    push Not at hcon
    exact hf₀ne (funext fun x => le_antisymm (hcon x) (hf₀nonneg x))
  obtain ⟨δ, hδpos, hδ1, hδε⟩ := exists_weil_delta (sInf_weilCoverSet_nonneg (f + f') f₀)
    (sInf_weilCoverSet_nonneg (⇑w) f₀) hε
  obtain ⟨h, hhc, hhs, hhle, hhF, V, hV, hV₁d, hV₂d⟩ := exists_weil_ratio hfc hf'c hfs hf's
    hfnonneg hf'nonneg w.continuous hws hwnn (fun x hx => hw1 hx) hδpos
  refine ⟨interior V, isOpen_interior, ⟨1, mem_interior_iff_mem_nhds.2 hV⟩, ?_⟩
  intro g hgc hgs hgnn hg hgU
  exact weil_bound hf₀c hf₀s hf₀nonneg hf₀ne hx₀ hfnonneg hf'nonneg hFc hFs w.continuous hws
    le_rfl le_rfl hδpos hδ1 hδε hhc hhs hhle hhF hV₁d hV₂d hgc hgs hgnn hg
    (fun u hu => interior_subset (hgU (subset_tsupport g (Function.mem_support.2 hu))))

end Kallenberg.Internal.Measure
