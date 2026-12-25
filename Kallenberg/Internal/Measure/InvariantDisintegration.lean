/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.Groups
public import Kallenberg.Kernel.Disintegration
public import Kallenberg.Measure.Localized

/-! # Auxiliary results for `Kallenberg.Invariance.Disintegration` -/

@[expose] public section

open scoped ENNReal NNReal MeasureTheory ProbabilityTheory
open Set Filter MeasureTheory ProbabilityTheory

namespace Kallenberg.Internal.Measure

section Subsingleton

variable {α : Type*} [MeasurableSpace α] [Subsingleton α]

/-- On a subsingleton type, absolute continuity is decided by the mass of `univ`. -/
theorem absolutelyContinuous_of_subsingleton {μ μ' : Measure α}
    (h : μ' univ = 0 → μ univ = 0) : μ ≪ μ' := by
  intro s hs
  rcases s.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  · have : s = univ := eq_univ_of_forall fun y ↦ by rwa [Subsingleton.elim y x]
    rw [this] at hs ⊢
    exact h hs

end Subsingleton

section SFiniteUniqueness

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- Every s-finite kernel is dominated, row by row, by a finite kernel. -/
theorem exists_isFiniteKernel_absolutelyContinuous (κ : Kernel α β) [IsSFiniteKernel κ] :
    ∃ ξ : Kernel α β, IsFiniteKernel ξ ∧ ∀ a, κ a ≪ ξ a := by
  have hwsum : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n < ∞ := by
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_lt_top
  let c : ℕ → α → ℝ≥0∞ := fun n a ↦ (2⁻¹ : ℝ≥0∞) ^ n * (1 + κ.seq n a univ)⁻¹
  have hc : ∀ n, Measurable (c n) := fun n ↦
    measurable_const.mul (measurable_const.add ((κ.seq n).measurable_coe MeasurableSet.univ)).inv
  have hc0 : ∀ n a, c n a ≠ 0 := fun n a ↦
    (ENNReal.mul_pos (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
      (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        (measure_lt_top (κ.seq n a) univ).ne⟩))).ne'
  let ξ : Kernel α β := Kernel.sum fun n ↦ (κ.seq n).withDensity fun a _ ↦ c n a
  have hξ : ∀ a, ξ a = Measure.sum fun n ↦ c n a • κ.seq n a := by
    intro a
    rw [Kernel.sum_apply]
    congr 1
    funext n
    rw [Kernel.withDensity_apply _ (by exact (hc n).comp measurable_fst), withDensity_const]
  refine ⟨ξ, ⟨⟨∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n, hwsum, fun a ↦ ?_⟩⟩, fun a ↦ ?_⟩
  · rw [hξ, Measure.sum_apply _ MeasurableSet.univ]
    refine ENNReal.tsum_le_tsum fun n ↦ ?_
    rw [Measure.smul_apply, smul_eq_mul, mul_assoc]
    refine mul_le_of_le_one_right' ?_
    rw [mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
  · have hκa : κ a = Measure.sum fun n ↦ κ.seq n a := by
      conv_lhs => rw [← Kernel.kernel_sum_seq κ]
      rw [Kernel.sum_apply]
    rw [hκa, hξ]
    refine Measure.AbsolutelyContinuous.mk ?_
    intro s hs hs0
    rw [Measure.sum_apply _ hs, ENNReal.tsum_eq_zero] at hs0 ⊢
    intro n
    have := hs0 n
    rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at this
    exact this.resolve_left (hc0 n a)

/-- An s-finite kernel dominated row by row by a finite kernel has a jointly measurable density
with respect to it (countably generated target). -/
theorem exists_eq_withDensity_of_absolutelyContinuous
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (κ : Kernel α β) [IsSFiniteKernel κ] (ξ : Kernel α β) [IsFiniteKernel ξ]
    (h : ∀ a, κ a ≪ ξ a) :
    ∃ k : α → β → ℝ≥0∞, Measurable (Function.uncurry k) ∧ κ = ξ.withDensity k := by
  have hm : ∀ n, Measurable (Function.uncurry ((κ.seq n).rnDeriv ξ)) := fun n ↦
    Kernel.measurable_rnDeriv _ _
  let k : α → β → ℝ≥0∞ := fun a b ↦ ∑' n, (κ.seq n).rnDeriv ξ a b
  have hkm : Measurable (Function.uncurry k) := by
    change Measurable fun p : α × β ↦ ∑' n, (κ.seq n).rnDeriv ξ p.1 p.2
    exact Measurable.tsum fun n ↦ hm n
  refine ⟨k, hkm, Kernel.ext fun a ↦ ?_⟩
  rw [Kernel.withDensity_apply _ hkm]
  have hsum : (ξ a).withDensity (k a) =
      Measure.sum fun n ↦ (ξ a).withDensity ((κ.seq n).rnDeriv ξ a) := by
    ext s hs
    rw [withDensity_apply _ hs, Measure.sum_apply _ hs]
    change ∫⁻ b in s, ∑' n, (κ.seq n).rnDeriv ξ a b ∂ξ a = _
    rw [lintegral_tsum (f := fun n b ↦ (κ.seq n).rnDeriv ξ a b)
      (fun n ↦ ((hm n).comp measurable_prodMk_left).aemeasurable)]
    congr 1
    funext n
    exact (withDensity_apply _ hs).symm
  rw [hsum]
  conv_lhs => rw [← Kernel.kernel_sum_seq κ]
  rw [Kernel.sum_apply]
  congr 1
  funext n
  have hle : κ.seq n a ≤ κ a := by
    conv_rhs => rw [← Kernel.kernel_sum_seq κ]
    rw [Kernel.sum_apply]
    exact Measure.le_sum (fun m ↦ κ.seq m a) n
  have habs : κ.seq n a ≪ ξ a := (Measure.absolutelyContinuous_of_le hle).trans (h a)
  exact (Kernel.withDensity_rnDeriv_eq habs).symm.trans (Kernel.withDensity_apply _ (hm n) a)

/-- Two densities against a finite kernel giving the same composition product with a finite
measure give almost everywhere the same rows. -/
theorem ae_eq_of_compProd_withDensity_eq {μ : Measure α} [IsFiniteMeasure μ] (ξ : Kernel α β)
    [IsFiniteKernel ξ] {k l : α → β → ℝ≥0∞} (hkm : Measurable (Function.uncurry k))
    (hlm : Measurable (Function.uncurry l)) [IsSFiniteKernel (ξ.withDensity k)]
    [IsSFiniteKernel (ξ.withDensity l)] (h : μ ⊗ₘ ξ.withDensity k = μ ⊗ₘ ξ.withDensity l) :
    ∀ᵐ a ∂μ, ξ.withDensity k a = ξ.withDensity l a := by
  rw [Measure.compProd_withDensity hkm, Measure.compProd_withDensity hlm] at h
  have h'' : (fun p : α × β ↦ k p.1 p.2) =ᵐ[μ ⊗ₘ ξ] fun p ↦ l p.1 p.2 :=
    (withDensity_eq_iff_of_sigmaFinite hkm.aemeasurable hlm.aemeasurable).1 h
  filter_upwards [Measure.ae_ae_of_ae_compProd h''] with a ha
  rw [Kernel.withDensity_apply _ hkm, Kernel.withDensity_apply _ hlm]
  exact withDensity_congr_ae ha

/-- Uniqueness of s-finite disintegration kernels against a finite measure. -/
theorem ae_eq_of_compProd_eq_of_isFiniteMeasure
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ : Measure α} [IsFiniteMeasure μ] {κ η : Kernel α β} [IsSFiniteKernel κ]
    [IsSFiniteKernel η] (h : μ ⊗ₘ κ = μ ⊗ₘ η) : ∀ᵐ a ∂μ, κ a = η a := by
  obtain ⟨ξ₁, hξ₁, h₁⟩ := exists_isFiniteKernel_absolutelyContinuous κ
  obtain ⟨ξ₂, hξ₂, h₂⟩ := exists_isFiniteKernel_absolutelyContinuous η
  have hκ : ∀ a, κ a ≪ (ξ₁ + ξ₂) a := fun a ↦ by
    rw [add_apply]
    exact (h₁ a).add_right _
  have hη : ∀ a, η a ≪ (ξ₁ + ξ₂) a := fun a ↦ by
    rw [add_apply, add_comm]
    exact (h₂ a).add_right _
  obtain ⟨k, hkm, hk⟩ := exists_eq_withDensity_of_absolutelyContinuous κ (ξ₁ + ξ₂) hκ
  obtain ⟨l, hlm, hl⟩ := exists_eq_withDensity_of_absolutelyContinuous η (ξ₁ + ξ₂) hη
  have hk' : IsSFiniteKernel ((ξ₁ + ξ₂).withDensity k) := by rw [← hk]; infer_instance
  have hl' : IsSFiniteKernel ((ξ₁ + ξ₂).withDensity l) := by rw [← hl]; infer_instance
  have h' : μ ⊗ₘ (ξ₁ + ξ₂).withDensity k = μ ⊗ₘ (ξ₁ + ξ₂).withDensity l := by
    rw [← hk, ← hl]
    exact h
  filter_upwards [ae_eq_of_compProd_withDensity_eq (ξ₁ + ξ₂) hkm hlm h'] with a ha
  rw [hk, hl]
  exact ha

/-- Uniqueness of s-finite disintegration kernels against a σ-finite measure, on a countably
generated target: equal composition products force almost-everywhere equal rows. -/
theorem ae_eq_of_compProd_eq_of_isSFiniteKernel
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    {μ : Measure α} [SigmaFinite μ] {κ η : Kernel α β} [IsSFiniteKernel κ]
    [IsSFiniteKernel η] (h : μ ⊗ₘ κ = μ ⊗ₘ η) : ∀ᵐ a ∂μ, κ a = η a := by
  obtain ⟨g, hgpos, hgm, hgint⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hgm' : Measurable fun a ↦ (g a : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hgm
  have : IsFiniteMeasure (μ.withDensity fun a ↦ (g a : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity (hgint.trans ENNReal.one_lt_top).ne
  have h' : (μ.withDensity fun a ↦ (g a : ℝ≥0∞)) ⊗ₘ κ =
      (μ.withDensity fun a ↦ (g a : ℝ≥0∞)) ⊗ₘ η := by
    rw [Measure.withDensity_compProd hgm', Measure.withDensity_compProd hgm', h]
  have hac : μ ≪ μ.withDensity fun a ↦ (g a : ℝ≥0∞) :=
    withDensity_absolutelyContinuous' hgm'.aemeasurable
      (Eventually.of_forall fun a ↦ by simpa using (hgpos a).ne')
  exact hac.ae_le (ae_eq_of_compProd_eq_of_isFiniteMeasure h')

/-- The image of a σ-finite measure under a measurable map with a measurable left inverse is
σ-finite. -/
theorem sigmaFinite_map_of_leftInverse (μ : Measure α) [SigmaFinite μ] {f : α → β}
    {g : β → α} (hf : Measurable f) (hg : Measurable g) (hgf : ∀ x, g (f x) = x) :
    SigmaFinite (μ.map f) := by
  obtain ⟨w, hwpos, hwm, hwint⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hwg : Measurable fun y ↦ (w (g y) : ℝ≥0∞) :=
    (measurable_coe_nnreal_ennreal.comp hwm).comp hg
  refine sigmaFinite_of_exists_pos_lintegral_lt_top (μ.map f) (fun y ↦ (w (g y) : ℝ≥0∞))
    hwg (fun y ↦ by simpa using hwpos (g y)) ?_
  rw [lintegral_map (f := fun y ↦ (w (g y) : ℝ≥0∞)) hwg hf]
  simp only [hgf]
  exact hwint.trans ENNReal.one_lt_top

/-- Integrals of a jointly measurable function against the rows of an s-finite kernel evaluated
along a measurable map depend measurably on the parameter. -/
theorem measurable_lintegral_kernel_comp {X : Type*} [MeasurableSpace X] (κ : Kernel α β)
    [IsSFiniteKernel κ] {a : X → α} (ha : Measurable a) {F : X × β → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun x ↦ ∫⁻ t, F (x, t) ∂(κ (a x)) := by
  have h := hF.lintegral_kernel_prod_right' (κ := κ.comap a ha)
  simp only [Kernel.comap_apply] at h
  exact h

/-- Almost-everywhere equal kernels have the same composition product. -/
theorem compProd_congr_of_ae {μ : Measure α} [SFinite μ] {κ η : Kernel α β} [IsSFiniteKernel κ]
    [IsSFiniteKernel η] (h : ∀ᵐ a ∂μ, κ a = η a) : μ ⊗ₘ κ = μ ⊗ₘ η := by
  ext A hA
  rw [Measure.compProd_apply hA, Measure.compProd_apply hA]
  exact lintegral_congr_ae (h.mono fun a ha ↦ by simp only [ha])

end SFiniteUniqueness

section Shift

variable {G S T : Type*} [Group G] [MeasurableSpace G]
  [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
  [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T]

/-- Shifting a composition product with an invariant base measure shifts its kernel:
`(ν ⊗ₘ κ).map (r • ·) = ν ⊗ₘ κʳ` with `κʳ s = (κ (r⁻¹ • s)).map (r • ·)`. -/
theorem map_smul_compProd (ν : Measure S) [SFinite ν] [SMulInvariantMeasure G S ν]
    (κ : Kernel S T) [IsSFiniteKernel κ] (r : G) :
    (ν ⊗ₘ κ).map (r • ·) =
      ν ⊗ₘ (κ.comap (r⁻¹ • ·) (measurable_const_smul _)).map (r • ·) := by
  have hr : Measurable (fun x : S × T ↦ r • x) := measurable_const_smul r
  have hrT : Measurable (fun t : T ↦ r • t) := measurable_const_smul r
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf hr, Measure.lintegral_compProd (f := fun x ↦ f (r • x)) (hf.comp hr),
    Measure.lintegral_compProd hf]
  have hG : Measurable fun s ↦ ∫⁻ t, f (s, t)
      ∂(((κ.comap (r⁻¹ • ·) (measurable_const_smul _)).map (r • ·)) s) :=
    hf.lintegral_kernel_prod_right'
  rw [← (measurePreserving_smul r ν).lintegral_comp hG]
  refine lintegral_congr fun s ↦ ?_
  show ∫⁻ t, f (r • (s, t)) ∂κ s = ∫⁻ t, f (r • s, t)
    ∂(((κ.comap (r⁻¹ • ·) (measurable_const_smul _)).map (r • ·)) (r • s))
  rw [Kernel.map_apply _ hrT, Kernel.comap_apply,
    lintegral_map (f := fun t ↦ f (r • s, t)) (hf.comp measurable_prodMk_left) hrT]
  simp only [inv_smul_smul]
  rfl

/-- Joint invariance of `ν ⊗ₘ κ`, for an invariant σ-finite `ν` and an s-finite kernel `κ` on a
countably generated target, is almost-everywhere equivariance of the rows of `κ`. -/
theorem smulInvariantMeasure_compProd_iff [MeasurableSpace.CountableOrCountablyGenerated S T]
    (ν : Measure S) [SigmaFinite ν] [SMulInvariantMeasure G S ν]
    (κ : Kernel S T) [IsSFiniteKernel κ] :
    SMulInvariantMeasure G (S × T) (ν ⊗ₘ κ) ↔
      ∀ r : G, ∀ᵐ s ∂ν, κ (r • s) = (κ s).map (r • ·) := by
  constructor
  · intro hinv r
    have hmap : (ν ⊗ₘ κ).map (r⁻¹ • ·) = ν ⊗ₘ κ := (measurePreserving_smul r⁻¹ (ν ⊗ₘ κ)).map_eq
    rw [map_smul_compProd ν κ r⁻¹] at hmap
    filter_upwards [ae_eq_of_compProd_eq_of_isSFiniteKernel hmap] with s hs
    have hs' : (κ (r • s)).map (r⁻¹ • ·) = κ s := by
      rw [← hs, Kernel.map_apply _ (measurable_const_smul _), Kernel.comap_apply, inv_inv]
    rw [← hs', Measure.map_map (measurable_const_smul r) (measurable_const_smul r⁻¹)]
    have hid : ((fun x : T ↦ r • x) ∘ fun x ↦ r⁻¹ • x) = id := funext fun t ↦ smul_inv_smul r t
    rw [hid, Measure.map_id]
  · intro h
    refine ⟨fun r ↦ ?_⟩
    intro A hA
    have hmap : (ν ⊗ₘ κ).map (r • ·) = ν ⊗ₘ κ := by
      rw [map_smul_compProd ν κ r]
      refine compProd_congr_of_ae ?_
      filter_upwards [(measurePreserving_smul r⁻¹ ν).quasiMeasurePreserving.ae (h r)] with s hs
      simp only [smul_inv_smul] at hs
      rw [Kernel.map_apply _ (measurable_const_smul _), Kernel.comap_apply, hs]
    rw [← Measure.map_apply (measurable_const_smul r) hA, hmap]

end Shift

section GroupBase

variable {G T : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T]

/-- Rows of an equivariant kernel on a group are recovered from the composition product by any
weight of unit integral, as in [kallenberg2021], Theorem 3.14 (ii). -/
theorem lintegral_kernel_eq_of_isEquivariant (lam : Measure G) [SFinite lam]
    (κ : Kernel G T) [IsSFiniteKernel κ] (hκ : κ.IsEquivariant G)
    {h : G → ℝ≥0∞} (hh : Measurable h) (h1 : ∫⁻ r, h r ∂lam = 1) (r : G) {f : T → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ t, f t ∂(κ r) = ∫⁻ q : G × T, h q.1 * f ((r * q.1⁻¹) • q.2) ∂(lam ⊗ₘ κ) := by
  have hr : ∀ s : G, κ s = (κ 1).map (s • ·) := fun s ↦ by
    rw [← hκ s 1, smul_eq_mul, mul_one]
  have hm : Measurable fun q : G × T ↦ h q.1 * f ((r * q.1⁻¹) • q.2) :=
    (hh.comp measurable_fst).mul
      (hf.comp ((measurable_const.mul measurable_fst.inv).smul measurable_snd))
  have hin : ∀ s : G, ∫⁻ t, h s * f ((r * s⁻¹) • t) ∂(κ s) = h s * ∫⁻ t, f t ∂(κ r) := by
    intro s
    rw [lintegral_const_mul (f := fun t ↦ f ((r * s⁻¹) • t)) _
      (hf.comp (measurable_const_smul _))]
    congr 1
    rw [hr s, hr r, lintegral_map (f := fun t ↦ f ((r * s⁻¹) • t))
      (hf.comp (measurable_const_smul _)) (measurable_const_smul s),
      lintegral_map hf (measurable_const_smul r)]
    refine lintegral_congr fun t ↦ ?_
    rw [smul_smul, inv_mul_cancel_right]
  calc ∫⁻ t, f t ∂(κ r) = ∫⁻ s, h s * ∫⁻ t, f t ∂(κ r) ∂lam := by
        rw [lintegral_mul_const _ hh, h1, one_mul]
    _ = ∫⁻ s, ∫⁻ t, h s * f ((r * s⁻¹) • t) ∂(κ s) ∂lam := lintegral_congr fun s ↦ (hin s).symm
    _ = _ := (Measure.lintegral_compProd hm).symm

/-- A σ-finite jointly invariant measure on `G × T` disintegrates against Haar measure with an
equivariant, s-finite, jointly σ-finite kernel: the skew map `(r, t) ↦ (r, r⁻¹ • t)` reduces
joint invariance to invariance under shifts of the group factor, then [kallenberg2021],
Theorem 3.10 applies. -/
theorem exists_equivariant_compProd_eq (lam : Measure G) [SigmaFinite lam]
    [lam.IsMulLeftInvariant] [NeZero lam]
    (ρ : Measure (G × T)) [SigmaFinite ρ] [SMulInvariantMeasure G (G × T) ρ] :
    ∃ κ : Kernel G T, IsSFiniteKernel κ ∧ Kernel.IsJointlySigmaFinite κ ∧
      κ.IsEquivariant G ∧ ρ = lam ⊗ₘ κ := by
  let ψ : G × T → G × T := fun q ↦ (q.1, q.1⁻¹ • q.2)
  let θ : G × T → G × T := fun q ↦ (q.1, q.1 • q.2)
  have hψ : Measurable ψ := measurable_fst.prodMk (measurable_fst.inv.smul measurable_snd)
  have hθ : Measurable θ := measurable_fst.prodMk (measurable_fst.smul measurable_snd)
  have hθψ : θ ∘ ψ = id := funext fun q ↦ by simp [θ, ψ]
  have hρρ' : ρ = (ρ.map ψ).map θ := by
    rw [Measure.map_map hθ hψ, hθψ, Measure.map_id]
  have hinv : ∀ g : G, (ρ.map ψ).map (Prod.map (g * ·) id) = ρ.map ψ := by
    intro g
    have hpm : Measurable (Prod.map (g * ·) (id : T → T)) :=
      (measurable_const_mul g).prodMap measurable_id
    have hcomm : Prod.map (g * ·) id ∘ ψ = ψ ∘ (fun q : G × T ↦ g • q) := by
      funext q
      simp [ψ, mul_inv_rev, smul_smul, mul_assoc]
    rw [Measure.map_map hpm hψ, hcomm, ← Measure.map_map hψ (measurable_const_smul g),
      (measurePreserving_smul g ρ).map_eq]
  obtain ⟨ν₀, ⟨hν₀, hρ'⟩, -⟩ := MeasureTheory.Measure.existsUnique_sFinite_eq_prod_of_map_prodMap_mul_left_eq lam hinv
  have hρ'σ : SigmaFinite (ρ.map ψ) := by
    obtain ⟨g, hgpos, hgm, hgint⟩ := exists_pos_lintegral_lt_of_sigmaFinite ρ one_ne_zero
    have hgθ : Measurable fun q ↦ (g (θ q) : ℝ≥0∞) :=
      (measurable_coe_nnreal_ennreal.comp hgm).comp hθ
    refine sigmaFinite_of_exists_pos_lintegral_lt_top (ρ.map ψ) (fun q ↦ (g (θ q) : ℝ≥0∞))
      hgθ (fun q ↦ by simpa using hgpos (θ q)) ?_
    rw [lintegral_map (f := fun q ↦ (g (θ q) : ℝ≥0∞)) hgθ hψ]
    have hq : ∀ q, θ (ψ q) = q := fun q ↦ congrFun hθψ q
    simp only [hq]
    exact hgint.trans ENNReal.one_lt_top
  have hν₀σ : SigmaFinite ν₀ := (MeasureTheory.Measure.sigmaFinite_iff_sigmaFinite_right_of_eq_prod lam hρ').1 hρ'σ
  have hsm : Measurable (fun p : G × T ↦ p.1 • p.2) := measurable_fst.smul measurable_snd
  let κ : Kernel G T := (Kernel.id ×ₖ Kernel.const G ν₀).map (fun p : G × T ↦ p.1 • p.2)
  have hκs : IsSFiniteKernel κ := Kernel.IsSFiniteKernel.map _ _
  have hκ : ∀ r, κ r = ν₀.map (r • ·) := by
    intro r
    simp only [κ]
    rw [Kernel.map_apply _ hsm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hsm measurable_prodMk_left]
    rfl
  have hequiv : κ.IsEquivariant G := by
    intro g r
    rw [hκ, hκ, Measure.map_map (measurable_const_smul g) (measurable_const_smul r)]
    congr 1
    funext t
    simp [smul_smul]
  have hρeq : ρ = lam ⊗ₘ κ := by
    rw [hρρ', hρ']
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_map hf hθ, lintegral_prod (fun x ↦ f (θ x)) (hf.comp hθ).aemeasurable,
      Measure.lintegral_compProd hf]
    refine lintegral_congr fun r ↦ ?_
    rw [hκ, lintegral_map (f := fun t ↦ f (r, t)) (hf.comp measurable_prodMk_left)
      (measurable_const_smul r)]
  obtain ⟨g₀, hg₀pos, hg₀m, hg₀int⟩ := exists_pos_lintegral_lt_of_sigmaFinite ν₀ one_ne_zero
  have hg₀r : ∀ r : G, Measurable fun t : T ↦ (g₀ (r⁻¹ • t) : ℝ≥0∞) := fun r ↦
    measurable_coe_nnreal_ennreal.comp (hg₀m.comp (measurable_const_smul _))
  refine ⟨κ, hκs, ⟨fun q ↦ (g₀ (q.1⁻¹ • q.2) : ℝ≥0∞), ?_, fun q ↦ ?_, fun r ↦ ?_⟩, hequiv,
    hρeq⟩
  · exact measurable_coe_nnreal_ennreal.comp
      (hg₀m.comp (measurable_fst.inv.smul measurable_snd))
  · simpa using hg₀pos _
  · show ∫⁻ t, (g₀ (r⁻¹ • t) : ℝ≥0∞) ∂(κ r) < ∞
    rw [hκ, lintegral_map (hg₀r r) (measurable_const_smul r)]
    simp only [inv_smul_smul]
    exact hg₀int.trans ENNReal.one_lt_top

/-- Skew factorization of a σ-finite jointly invariant measure on `G × T`: there is a σ-finite
`ν₀` on `T` with `∫ f dρ = ∫∫ f (r, r • t) ν₀(dt) lam(dr)` ([kallenberg2021], Theorem 3.14,
through Theorem 3.10). -/
theorem exists_skew_factorization (lam : Measure G) [SigmaFinite lam]
    [lam.IsMulLeftInvariant] [NeZero lam]
    (ρ : Measure (G × T)) [SigmaFinite ρ] [SMulInvariantMeasure G (G × T) ρ] :
    ∃ ν₀ : Measure T, SigmaFinite ν₀ ∧ ∀ f : G × T → ℝ≥0∞, Measurable f →
      ∫⁻ q, f q ∂ρ = ∫⁻ r, ∫⁻ t, f (r, r • t) ∂ν₀ ∂lam := by
  let ψ : G × T → G × T := fun q ↦ (q.1, q.1⁻¹ • q.2)
  let θ : G × T → G × T := fun q ↦ (q.1, q.1 • q.2)
  have hψ : Measurable ψ := measurable_fst.prodMk (measurable_fst.inv.smul measurable_snd)
  have hθ : Measurable θ := measurable_fst.prodMk (measurable_fst.smul measurable_snd)
  have hθψ : θ ∘ ψ = id := funext fun q ↦ by simp [θ, ψ]
  have hρρ' : ρ = (ρ.map ψ).map θ := by
    rw [Measure.map_map hθ hψ, hθψ, Measure.map_id]
  have hinv : ∀ g : G, (ρ.map ψ).map (Prod.map (g * ·) id) = ρ.map ψ := by
    intro g
    have hpm : Measurable (Prod.map (g * ·) (id : T → T)) :=
      (measurable_const_mul g).prodMap measurable_id
    have hcomm : Prod.map (g * ·) id ∘ ψ = ψ ∘ (fun q : G × T ↦ g • q) := by
      funext q
      simp [ψ, mul_inv_rev, smul_smul, mul_assoc]
    rw [Measure.map_map hpm hψ, hcomm, ← Measure.map_map hψ (measurable_const_smul g),
      (measurePreserving_smul g ρ).map_eq]
  obtain ⟨ν₀, ⟨hν₀, hρ'⟩, -⟩ := MeasureTheory.Measure.existsUnique_sFinite_eq_prod_of_map_prodMap_mul_left_eq lam hinv
  have hρ'σ : SigmaFinite (ρ.map ψ) :=
    sigmaFinite_map_of_leftInverse ρ hψ hθ (fun q ↦ congrFun hθψ q)
  have hν₀σ : SigmaFinite ν₀ := (MeasureTheory.Measure.sigmaFinite_iff_sigmaFinite_right_of_eq_prod lam hρ').1 hρ'σ
  refine ⟨ν₀, hν₀σ, fun f hf ↦ ?_⟩
  calc ∫⁻ q, f q ∂ρ = ∫⁻ q, f q ∂((lam.prod ν₀).map θ) := by rw [← hρ', ← hρρ']
    _ = ∫⁻ r, ∫⁻ t, f (r, r • t) ∂ν₀ ∂lam :=
      (lintegral_map hf hθ).trans (lintegral_prod _ (hf.comp hθ).aemeasurable)

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- The kernel `x ↦ (η x).map (g x • ·)` obtained by shifting the rows of an s-finite kernel by a
measurable group-valued function is an s-finite kernel. -/
theorem exists_kernel_map_smul {X : Type*} [MeasurableSpace X] (η : Kernel X T)
    [IsSFiniteKernel η] (g : X → G) (hg : Measurable g) :
    ∃ κ : Kernel X T, IsSFiniteKernel κ ∧ ∀ x, κ x = (η x).map (g x • ·) := by
  have hsm : Measurable (fun p : G × T ↦ p.1 • p.2) := measurable_fst.smul measurable_snd
  refine ⟨(Kernel.deterministic g hg ×ₖ η).map (fun p : G × T ↦ p.1 • p.2),
    Kernel.IsSFiniteKernel.map _ _, fun x ↦ ?_⟩
  rw [Kernel.map_apply _ hsm, Kernel.prod_apply, Kernel.deterministic_apply,
    Measure.dirac_prod, Measure.map_map hsm measurable_prodMk_left]
  rfl

end GroupBase

section Repeated

variable {G S T : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
  [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T]

/-- Repeated invariant disintegration ([kallenberg2021], Corollary 3.15 (i)–(ii)): a σ-finite
jointly invariant measure on `(G × S) × T` is `(lam ⊗ₘ ν) ⊗ₘ μ` for s-finite, jointly σ-finite,
equivariant kernels generated by a σ-finite `ν₀` on `S` and a kernel `μ₀` from `S` to `T`. -/
theorem exists_repeated_invariant_disintegration [StandardBorelSpace T]
    (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam]
    (ρ : Measure ((G × S) × T)) [SigmaFinite ρ] [SMulInvariantMeasure G ((G × S) × T) ρ] :
    ∃ (ν : Kernel G S) (μ : Kernel (G × S) T) (ν₀ : Measure S) (μ₀ : Kernel S T),
      IsSFiniteKernel ν ∧ IsSFiniteKernel μ ∧ SigmaFinite ν₀ ∧ IsSFiniteKernel μ₀ ∧
      SigmaFinite (ν₀ ⊗ₘ μ₀) ∧
      Kernel.IsJointlySigmaFinite ν ∧ Kernel.IsJointlySigmaFinite μ ∧
      ν.IsEquivariant G ∧ μ.IsEquivariant G ∧ ρ = (lam ⊗ₘ ν) ⊗ₘ μ ∧
      (∀ r : G, ν r = ν₀.map (r • ·)) ∧
      (∀ (r : G) (s : S), μ (r, s) = (μ₀ (r⁻¹ • s)).map (r • ·)) := by
  let a : (G × S) × T → G × (S × T) := fun x ↦ (x.1.1, (x.1.2, x.2))
  let b : G × (S × T) → (G × S) × T := fun y ↦ ((y.1, y.2.1), y.2.2)
  have ha : Measurable a := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hb : Measurable b := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have : SigmaFinite (ρ.map a) := sigmaFinite_map_of_leftInverse ρ ha hb (fun _ ↦ rfl)
  have : SMulInvariantMeasure G (G × (S × T)) (ρ.map a) := by
    refine ⟨fun c ↦ ?_⟩
    intro A hA
    rw [Measure.map_apply ha (measurable_const_smul c hA), Measure.map_apply ha hA]
    exact SMulInvariantMeasure.measure_preimage_smul c (ha hA)
  obtain ⟨ν₀', hν₀'σ, hint⟩ := exists_skew_factorization lam (ρ.map a)
  obtain ⟨ν₀, μ₀, hν₀σ, -, hμ₀s, hμ₀j, hν₀'eq⟩ := MeasureTheory.Measure.exists_isJointlySigmaFinite_eq_compProd ν₀'
  obtain ⟨ν, hνs, hν⟩ := exists_kernel_map_smul (Kernel.const G ν₀) id measurable_id
  obtain ⟨μ, hμs, hμ⟩ := exists_kernel_map_smul
    (μ₀.comap (fun p : G × S ↦ p.1⁻¹ • p.2) (measurable_fst.inv.smul measurable_snd))
    Prod.fst measurable_fst
  have hν' : ∀ r : G, ν r = ν₀.map (r • ·) := fun r ↦ by
    simp only [hν, Kernel.const_apply, id_eq]
  have hμ' : ∀ (r : G) (s : S), μ (r, s) = (μ₀ (r⁻¹ • s)).map (r • ·) := fun r s ↦ by
    simp only [hμ, Kernel.comap_apply]
  have hνe : ν.IsEquivariant G := by
    intro g r
    rw [hν', hν', Measure.map_map (measurable_const_smul g) (measurable_const_smul r)]
    congr 1
    funext t
    simp [smul_smul]
  have hμe : μ.IsEquivariant G := by
    intro g x
    obtain ⟨r, s⟩ := x
    show μ (g • r, g • s) = (μ (r, s)).map (g • ·)
    have hgs : (g • r)⁻¹ • g • s = r⁻¹ • s := by
      simp only [smul_eq_mul, smul_smul, mul_inv_rev, inv_mul_cancel_right]
    rw [hμ', hμ', Measure.map_map (measurable_const_smul g) (measurable_const_smul r), hgs]
    congr 1
    funext t
    simp [smul_smul]
  have hρeq : ρ = (lam ⊗ₘ ν) ⊗ₘ μ := by
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    have hfb : Measurable (f ∘ b) := hf.comp hb
    calc ∫⁻ x, f x ∂ρ = ∫⁻ x, (f ∘ b) (a x) ∂ρ := rfl
      _ = ∫⁻ y, (f ∘ b) y ∂(ρ.map a) := (lintegral_map hfb ha).symm
      _ = ∫⁻ r, ∫⁻ u, f ((r, r • u.1), r • u.2) ∂ν₀' ∂lam := hint _ hfb
      _ = ∫⁻ r, ∫⁻ s, ∫⁻ t, f ((r, r • s), r • t) ∂(μ₀ s) ∂ν₀ ∂lam := by
          refine lintegral_congr fun r ↦ ?_
          rw [hν₀'eq]
          exact Measure.lintegral_compProd (f := fun u : S × T ↦ f ((r, r • u.1), r • u.2))
            (hf.comp ((measurable_const.prodMk (measurable_fst.const_smul r)).prodMk
              (measurable_snd.const_smul r)))
      _ = ∫⁻ x, f x ∂((lam ⊗ₘ ν) ⊗ₘ μ) := by
          rw [Measure.lintegral_compProd hf,
            Measure.lintegral_compProd hf.lintegral_kernel_prod_right']
          refine lintegral_congr fun r ↦ ?_
          rw [hν', lintegral_map (f := fun s ↦ ∫⁻ t, f ((r, s), t) ∂(μ (r, s)))
            ((hf.lintegral_kernel_prod_right' (κ := μ)).comp measurable_prodMk_left)
            (measurable_const_smul r)]
          refine lintegral_congr fun s ↦ ?_
          rw [hμ', lintegral_map (f := fun t ↦ f ((r, r • s), t))
            (hf.comp measurable_prodMk_left) (measurable_const_smul r), inv_smul_smul]
  obtain ⟨g₀, hg₀pos, hg₀m, hg₀int⟩ := exists_pos_lintegral_lt_of_sigmaFinite ν₀ one_ne_zero
  obtain ⟨f₀, hf₀m, hf₀pos, hf₀fin⟩ := hμ₀j
  have hPσ : SigmaFinite (ν₀ ⊗ₘ μ₀) := by
    rw [← hν₀'eq]
    exact hν₀'σ
  refine ⟨ν, μ, ν₀, μ₀, hνs, hμs, hν₀σ, hμ₀s, hPσ, ⟨fun q ↦ (g₀ (q.1⁻¹ • q.2) : ℝ≥0∞),
    measurable_coe_nnreal_ennreal.comp (hg₀m.comp (measurable_fst.inv.smul measurable_snd)),
    fun q ↦ by simpa using hg₀pos _, fun r ↦ ?_⟩,
    ⟨fun q ↦ f₀ (q.1.1⁻¹ • q.1.2, q.1.1⁻¹ • q.2),
    hf₀m.comp ((measurable_fst.fst.inv.smul measurable_fst.snd).prodMk
      (measurable_fst.fst.inv.smul measurable_snd)), fun q ↦ hf₀pos _, fun p ↦ ?_⟩,
    hνe, hμe, hρeq, hν', hμ'⟩
  · show ∫⁻ t, (g₀ (r⁻¹ • t) : ℝ≥0∞) ∂(ν r) < ∞
    rw [hν', lintegral_map (f := fun t ↦ (g₀ (r⁻¹ • t) : ℝ≥0∞))
      (measurable_coe_nnreal_ennreal.comp (hg₀m.comp (measurable_const_smul _)))
      (measurable_const_smul r)]
    simp only [inv_smul_smul]
    exact hg₀int.trans ENNReal.one_lt_top
  · obtain ⟨r, s⟩ := p
    show ∫⁻ t, f₀ (r⁻¹ • s, r⁻¹ • t) ∂(μ (r, s)) < ∞
    rw [hμ', lintegral_map (f := fun t ↦ f₀ (r⁻¹ • s, r⁻¹ • t))
      (hf₀m.comp (measurable_const.prodMk (measurable_const_smul _))) (measurable_const_smul r)]
    simp only [inv_smul_smul]
    exact hf₀fin _

omit [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSMul₂ G S] in
/-- A kernel on `G × S` generated by a kernel `η` from `S` to `T`, in the sense of
[kallenberg2021], Corollary 3.15 (ii), is equivariant. -/
theorem isEquivariant_of_generated {η : Kernel S T} {μ : Kernel (G × S) T}
    (hμ : ∀ (r : G) (s : S), μ (r, s) = (η (r⁻¹ • s)).map (r • ·)) : μ.IsEquivariant G := by
  intro g x
  obtain ⟨r, s⟩ := x
  show μ (g • r, g • s) = (μ (r, s)).map (g • ·)
  have hgs : (g • r)⁻¹ • g • s = r⁻¹ • s := by
    simp only [smul_eq_mul, smul_smul, mul_inv_rev, inv_mul_cancel_right]
  rw [hμ, hμ, Measure.map_map (measurable_const_smul g) (measurable_const_smul r), hgs]
  congr 1
  funext t
  simp [smul_smul]

omit [MeasurableMul₂ G] in
/-- A kernel on `G × S` generated by a jointly σ-finite kernel `η` is jointly σ-finite. -/
theorem isJointlySigmaFinite_of_generated {η : Kernel S T} {μ : Kernel (G × S) T}
    (hη : Kernel.IsJointlySigmaFinite η)
    (hμ : ∀ (r : G) (s : S), μ (r, s) = (η (r⁻¹ • s)).map (r • ·)) :
    Kernel.IsJointlySigmaFinite μ := by
  obtain ⟨f₀, hf₀m, hf₀pos, hf₀fin⟩ := hη
  refine ⟨fun q ↦ f₀ (q.1.1⁻¹ • q.1.2, q.1.1⁻¹ • q.2),
    hf₀m.comp ((measurable_fst.fst.inv.smul measurable_fst.snd).prodMk
      (measurable_fst.fst.inv.smul measurable_snd)), fun q ↦ hf₀pos _, fun p ↦ ?_⟩
  obtain ⟨r, s⟩ := p
  show ∫⁻ t, f₀ (r⁻¹ • s, r⁻¹ • t) ∂(μ (r, s)) < ∞
  rw [hμ, lintegral_map (f := fun t ↦ f₀ (r⁻¹ • s, r⁻¹ • t))
    (hf₀m.comp (measurable_const.prodMk (measurable_const_smul _))) (measurable_const_smul r)]
  simp only [inv_smul_smul]
  exact hf₀fin _

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- Integrals against a repeated product generated by `ν₁` and `η`, as in [kallenberg2021],
Corollary 3.15 (ii), reduce to integrals against `lam` and `ν₁ ⊗ₘ η`. -/
theorem lintegral_repeated_generated (lam : Measure G) [SFinite lam] (ν₁ : Measure S)
    [SFinite ν₁] (η : Kernel S T) [IsSFiniteKernel η] (ν : Kernel G S) [IsSFiniteKernel ν]
    (μ : Kernel (G × S) T) [IsSFiniteKernel μ] (hν : ∀ r, ν r = ν₁.map (r • ·))
    (hμ : ∀ (r : G) (s : S), μ (r, s) = (η (r⁻¹ • s)).map (r • ·))
    {f : (G × S) × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂((lam ⊗ₘ ν) ⊗ₘ μ) =
      ∫⁻ r, ∫⁻ u, f ((r, r • u.1), r • u.2) ∂(ν₁ ⊗ₘ η) ∂lam := by
  have hR : ∀ r : G, ∫⁻ u, f ((r, r • u.1), r • u.2) ∂(ν₁ ⊗ₘ η) =
      ∫⁻ s, ∫⁻ t, f ((r, r • s), r • t) ∂(η s) ∂ν₁ := fun r ↦
    Measure.lintegral_compProd (f := fun u : S × T ↦ f ((r, r • u.1), r • u.2))
      (hf.comp ((measurable_const.prodMk (measurable_fst.const_smul r)).prodMk
        (measurable_snd.const_smul r)))
  rw [Measure.lintegral_compProd hf, Measure.lintegral_compProd hf.lintegral_kernel_prod_right']
  refine lintegral_congr fun r ↦ ?_
  rw [hR r, hν, lintegral_map (f := fun s ↦ ∫⁻ t, f ((r, s), t) ∂(μ (r, s)))
    ((hf.lintegral_kernel_prod_right' (κ := μ)).comp measurable_prodMk_left)
    (measurable_const_smul r)]
  refine lintegral_congr fun s ↦ ?_
  rw [hμ, lintegral_map (f := fun t ↦ f ((r, r • s), t))
    (hf.comp measurable_prodMk_left) (measurable_const_smul r), inv_smul_smul]

/-- [kallenberg2021], Corollary 3.15 (iv), modified statement: a jointly σ-finite equivariant
competitor `ν` whose product with Haar measure dominates the `(G × S)`-marginal of `ρ` carries a
repeated invariant disintegration of `ρ`. -/
theorem exists_repeated_disintegration_of_competitor [StandardBorelSpace T]
    (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam]
    (ρ : Measure ((G × S) × T)) [SigmaFinite ρ] [SMulInvariantMeasure G ((G × S) × T) ρ]
    (ν : Kernel G S) [IsSFiniteKernel ν] (hν : Kernel.IsJointlySigmaFinite ν)
    (hinv : ν.IsEquivariant G)
    (hac : ρ.map (fun x : (G × S) × T ↦ (x.1.1, x.1.2)) ≪ lam ⊗ₘ ν) :
    ∃ μ : Kernel (G × S) T, IsSFiniteKernel μ ∧ Kernel.IsJointlySigmaFinite μ ∧
      μ.IsEquivariant G ∧ ρ = (lam ⊗ₘ ν) ⊗ₘ μ := by
  obtain ⟨ν', μ', ν₀, μ₀, hν's, hμ's, hν₀, hμ₀, hPσ, -, -, -, -, hρ, hν', hμ'⟩ :=
    exists_repeated_invariant_disintegration lam ρ
  have hρint : ∀ f : (G × S) × T → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂ρ = ∫⁻ r, ∫⁻ u, f ((r, r • u.1), r • u.2) ∂(ν₀ ⊗ₘ μ₀) ∂lam := fun f hf ↦ by
    rw [hρ]
    exact lintegral_repeated_generated lam ν₀ μ₀ ν' μ' hν' hμ' hf
  have hν₁ : SigmaFinite (ν 1) := Kernel.sigmaFinite_of_isJointlySigmaFinite hν 1
  have hνr : ∀ r : G, ν r = (ν 1).map (r • ·) := fun r ↦ by
    rw [← hinv r 1, smul_eq_mul, mul_one]
  have hpr : Measurable (fun x : (G × S) × T ↦ (x.1.1, x.1.2)) :=
    measurable_fst.fst.prodMk measurable_fst.snd
  -- the first marginal of the generating measure is dominated by `ν 1`
  have hPν₁ : (ν₀ ⊗ₘ μ₀).fst ≪ ν 1 := by
    refine Measure.AbsolutelyContinuous.mk ?_
    intro A hA hA0
    let E : Set (G × S) := {p | p.1⁻¹ • p.2 ∈ A}
    have hE : MeasurableSet E := (measurable_fst.inv.smul measurable_snd) hA
    have hrow : ∀ r : G, ν r (Prod.mk r ⁻¹' E) = 0 := by
      intro r
      rw [hνr, Measure.map_apply (measurable_const_smul r) (measurable_prodMk_left hE)]
      have hset : (fun s ↦ r • s) ⁻¹' (Prod.mk r ⁻¹' E) = A := by
        ext s
        simp [E]
      rw [hset, hA0]
    have hE0 : (lam ⊗ₘ ν) E = 0 := by
      rw [Measure.compProd_apply hE]
      simp only [hrow, lintegral_zero]
    have hρE : ρ ((fun x : (G × S) × T ↦ (x.1.1, x.1.2)) ⁻¹' E) = 0 := by
      rw [← Measure.map_apply hpr hE]
      exact hac hE0
    have key := hρint (((fun x : (G × S) × T ↦ (x.1.1, x.1.2)) ⁻¹' E).indicator 1)
      (measurable_one.indicator (hpr hE))
    rw [lintegral_indicator_one (hpr hE), hρE] at key
    have hin : ∀ r : G, ∫⁻ u, ((fun x : (G × S) × T ↦ (x.1.1, x.1.2)) ⁻¹' E).indicator 1
        ((r, r • u.1), r • u.2) ∂(ν₀ ⊗ₘ μ₀) = (ν₀ ⊗ₘ μ₀).fst A := by
      intro r
      rw [Measure.fst_apply hA, ← lintegral_indicator_one (measurable_fst hA)]
      refine lintegral_congr fun u ↦ ?_
      have hmem : ((r, r • u.1), r • u.2) ∈ (fun x : (G × S) × T ↦ (x.1.1, x.1.2)) ⁻¹' E ↔
          u ∈ Prod.fst ⁻¹' A := by
        show r⁻¹ • r • u.1 ∈ A ↔ u.1 ∈ A
        rw [inv_smul_smul]
      by_cases hu : u ∈ Prod.fst ⁻¹' A
      · simp only [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.2 hu), Pi.one_apply]
      · simp only [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h ↦ hu (hmem.1 h))]
    simp only [hin, lintegral_const] at key
    rcases mul_eq_zero.1 key.symm with h | h
    · exact h
    · exact absurd (Measure.measure_univ_eq_zero.1 h) (NeZero.ne lam)
  -- re-disintegrate the generating measure against `ν 1`
  obtain ⟨ν₂, η₂, hν₂σ, ⟨hν₂P, -⟩, hη₂s, hη₂j, hPeq⟩ := MeasureTheory.Measure.exists_isJointlySigmaFinite_eq_compProd (ν₀ ⊗ₘ μ₀)
  have hν₂ν₁ : ν₂ ≪ ν 1 := hν₂P.trans hPν₁
  have hdm : Measurable (ν₂.rnDeriv (ν 1)) := Measure.measurable_rnDeriv ν₂ (ν 1)
  let d₁ : S → ℝ≥0∞ := fun s ↦ ((ν₂.rnDeriv (ν 1) s).toNNReal : ℝ≥0∞)
  have hd₁m : Measurable d₁ := measurable_coe_nnreal_ennreal.comp hdm.ennreal_toNNReal
  have hdd₁ : ν₂.rnDeriv (ν 1) =ᵐ[ν 1] d₁ :=
    (Measure.rnDeriv_lt_top ν₂ (ν 1)).mono fun s hs ↦ (ENNReal.coe_toNNReal hs.ne).symm
  have hν₂eq : (ν 1).withDensity d₁ = ν₂ := by
    rw [← withDensity_congr_ae hdd₁]
    exact Measure.withDensity_rnDeriv_eq ν₂ (ν 1) hν₂ν₁
  let k : S → T → ℝ≥0∞ := fun s _ ↦ d₁ s
  have hkm : Measurable (Function.uncurry k) := hd₁m.comp measurable_fst
  have hηs : IsSFiniteKernel (η₂.withDensity k) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.coe_ne_top
  have hPη : ν₀ ⊗ₘ μ₀ = ν 1 ⊗ₘ η₂.withDensity k := by
    rw [Measure.compProd_withDensity hkm, ← Measure.withDensity_compProd hd₁m, hν₂eq, hPeq]
  have hηj : Kernel.IsJointlySigmaFinite (η₂.withDensity k) := by
    obtain ⟨f₂, hf₂m, hf₂pos, hf₂fin⟩ := hη₂j
    refine ⟨f₂, hf₂m, hf₂pos, fun s ↦ ?_⟩
    rw [Kernel.withDensity_apply _ hkm]
    change ∫⁻ t, f₂ (s, t) ∂((η₂ s).withDensity fun _ ↦ d₁ s) < ∞
    rw [withDensity_const, lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hf₂fin s)
  obtain ⟨μ, hμs, hμ⟩ := exists_kernel_map_smul
    ((η₂.withDensity k).comap (fun p : G × S ↦ p.1⁻¹ • p.2)
      (measurable_fst.inv.smul measurable_snd)) Prod.fst measurable_fst
  have hμ'' : ∀ (r : G) (s : S), μ (r, s) = ((η₂.withDensity k) (r⁻¹ • s)).map (r • ·) :=
    fun r s ↦ by simp only [hμ, Kernel.comap_apply]
  refine ⟨μ, hμs, isJointlySigmaFinite_of_generated hηj hμ'', isEquivariant_of_generated hμ'',
    Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  rw [hρint f hf, lintegral_repeated_generated lam (ν 1) (η₂.withDensity k) ν μ hνr hμ'' hf,
    hPη]

end Repeated

section Proper

variable {G S T : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
  [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T]

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- A σ-finite measure on `S × T` dominated by a σ-finite `ν` on its first marginal
disintegrates against `ν` with an s-finite, jointly σ-finite kernel (countably generated
target), by [kallenberg2021], Theorem 3.4 and a Radon–Nikodym density. -/
theorem exists_compProd_eq_of_fst_ac [StandardBorelSpace T] (ρ : Measure (S × T))
    [SigmaFinite ρ] (ν : Measure S) [SigmaFinite ν] (h : ρ.fst ≪ ν) :
    ∃ κ : Kernel S T, IsSFiniteKernel κ ∧ Kernel.IsJointlySigmaFinite κ ∧ ρ = ν ⊗ₘ κ := by
  obtain ⟨ν₂, η₂, hν₂σ, ⟨hν₂P, -⟩, hη₂s, hη₂j, hPeq⟩ := MeasureTheory.Measure.exists_isJointlySigmaFinite_eq_compProd ρ
  have hν₂ν : ν₂ ≪ ν := hν₂P.trans h
  have hdm : Measurable (ν₂.rnDeriv ν) := Measure.measurable_rnDeriv ν₂ ν
  let d₁ : S → ℝ≥0∞ := fun s ↦ ((ν₂.rnDeriv ν s).toNNReal : ℝ≥0∞)
  have hd₁m : Measurable d₁ := measurable_coe_nnreal_ennreal.comp hdm.ennreal_toNNReal
  have hdd₁ : ν₂.rnDeriv ν =ᵐ[ν] d₁ :=
    (Measure.rnDeriv_lt_top ν₂ ν).mono fun s hs ↦ (ENNReal.coe_toNNReal hs.ne).symm
  have hν₂eq : ν.withDensity d₁ = ν₂ := by
    rw [← withDensity_congr_ae hdd₁]
    exact Measure.withDensity_rnDeriv_eq ν₂ ν hν₂ν
  let k : S → T → ℝ≥0∞ := fun s _ ↦ d₁ s
  have hkm : Measurable (Function.uncurry k) := hd₁m.comp measurable_fst
  have hηs : IsSFiniteKernel (η₂.withDensity k) :=
    Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.coe_ne_top
  have hηj : Kernel.IsJointlySigmaFinite (η₂.withDensity k) := by
    obtain ⟨f₂, hf₂m, hf₂pos, hf₂fin⟩ := hη₂j
    refine ⟨f₂, hf₂m, hf₂pos, fun s ↦ ?_⟩
    rw [Kernel.withDensity_apply _ hkm]
    change ∫⁻ t, f₂ (s, t) ∂((η₂ s).withDensity fun _ ↦ d₁ s) < ∞
    rw [withDensity_const, lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hf₂fin s)
  refine ⟨η₂.withDensity k, hηs, hηj, ?_⟩
  rw [Measure.compProd_withDensity hkm, ← Measure.withDensity_compProd hd₁m, hν₂eq, hPeq]

/-- For a proper action ([kallenberg2021], before Lemma 3.11) and a σ-finite invariant `ρ` on
`S × T`, there is a positive, measurable, strictly invariant weight `H` with
`∫ g(s) H(s, t) ρ(ds dt) < ∞`, where `g` is the normalizing function. -/
theorem exists_invariant_weight (lam : Measure G) [SigmaFinite lam]
    [lam.IsMulLeftInvariant] [NeZero lam]
    (ρ : Measure (S × T)) [SigmaFinite ρ] [SMulInvariantMeasure G (S × T) ρ]
    {g : S → ℝ≥0} (hg : lam.IsNormalizing g) :
    ∃ H : S × T → ℝ≥0∞, Measurable H ∧ (∀ x, 0 < H x) ∧ (∀ (r : G) x, H (r • x) = H x) ∧
      ∫⁻ x, (g x.1 : ℝ≥0∞) * H x ∂ρ < ∞ := by
  let N : S → ℝ≥0∞ := fun s ↦ ∫⁻ q, (g (q • s) : ℝ≥0∞) ∂lam
  have hgq : Measurable fun p : G × S ↦ (g (p.1 • p.2) : ℝ≥0∞) :=
    (hg.measurable.comp (measurable_fst.smul measurable_snd)).coe_nnreal_ennreal
  have hN : Measurable N := hgq.lintegral_prod_left'
  have hNfst : Measurable fun x : S × T ↦ N x.1 := hN.comp measurable_fst
  have : SigmaFinite (ρ.withDensity fun x ↦ N x.1) :=
    SigmaFinite.withDensity_of_ne_top (Eventually.of_forall fun x ↦ (hg.lintegral_lt_top x.1).ne)
  obtain ⟨k, hkpos, hkm, hkint⟩ :=
    exists_pos_lintegral_lt_of_sigmaFinite (ρ.withDensity fun x ↦ N x.1) one_ne_zero
  have hkm' : Measurable fun x ↦ (k x : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp hkm
  have hkq : Measurable fun p : G × (S × T) ↦ (k (p.1⁻¹ • p.2) : ℝ≥0∞) :=
    hkm'.comp (measurable_fst.inv.smul measurable_snd)
  let H : S × T → ℝ≥0∞ := fun x ↦ ∫⁻ q, (k (q⁻¹ • x) : ℝ≥0∞) ∂lam
  have hH : Measurable H := hkq.lintegral_prod_left'
  have hkx : ∀ x : S × T, Measurable fun q : G ↦ (k (q⁻¹ • x) : ℝ≥0∞) := fun x ↦
    hkm'.comp (measurable_inv.smul_const x)
  have hI : ∫⁻ x, (g x.1 : ℝ≥0∞) * H x ∂ρ = ∫⁻ x, N x.1 * k x ∂ρ := by
    have hj : Measurable fun p : (S × T) × G ↦ (g p.1.1 : ℝ≥0∞) * (k (p.2⁻¹ • p.1) : ℝ≥0∞) :=
      (hg.measurable.comp measurable_fst.fst).coe_nnreal_ennreal.mul
        (hkm'.comp (measurable_snd.inv.smul measurable_fst))
    have hj2 : Measurable fun p : G × (S × T) ↦ (g (p.1 • p.2.1) : ℝ≥0∞) * (k p.2 : ℝ≥0∞) :=
      (hg.measurable.comp (measurable_fst.smul measurable_snd.fst)).coe_nnreal_ennreal.mul
        (hkm'.comp measurable_snd)
    calc ∫⁻ x, (g x.1 : ℝ≥0∞) * H x ∂ρ
        = ∫⁻ x, ∫⁻ q, (g x.1 : ℝ≥0∞) * (k (q⁻¹ • x) : ℝ≥0∞) ∂lam ∂ρ :=
          lintegral_congr fun x ↦ (lintegral_const_mul _ (hkx x)).symm
      _ = ∫⁻ q, ∫⁻ x, (g x.1 : ℝ≥0∞) * (k (q⁻¹ • x) : ℝ≥0∞) ∂ρ ∂lam :=
          lintegral_lintegral_swap (by exact hj.aemeasurable)
      _ = ∫⁻ q, ∫⁻ x, (g (q • x).1 : ℝ≥0∞) * (k (q⁻¹ • q • x) : ℝ≥0∞) ∂ρ ∂lam := by
          refine lintegral_congr fun q ↦ ?_
          have hq : Measurable fun x : S × T ↦ (g x.1 : ℝ≥0∞) * (k (q⁻¹ • x) : ℝ≥0∞) :=
            hj.comp (measurable_id.prodMk measurable_const)
          exact ((measurePreserving_smul q ρ).lintegral_comp hq).symm
      _ = ∫⁻ q, ∫⁻ x, (g (q • x.1) : ℝ≥0∞) * (k x : ℝ≥0∞) ∂ρ ∂lam := by
          simp only [inv_smul_smul, Prod.smul_fst]
      _ = ∫⁻ x, ∫⁻ q, (g (q • x.1) : ℝ≥0∞) * (k x : ℝ≥0∞) ∂lam ∂ρ :=
          lintegral_lintegral_swap (by exact hj2.aemeasurable)
      _ = ∫⁻ x, N x.1 * k x ∂ρ := lintegral_congr fun x ↦
          lintegral_mul_const _ (hg.measurable.comp (measurable_smul_const x.1)).coe_nnreal_ennreal
  refine ⟨H, hH, fun x ↦ ?_, fun r x ↦ ?_, ?_⟩
  · show 0 < ∫⁻ q, (k (q⁻¹ • x) : ℝ≥0∞) ∂lam
    rw [pos_iff_ne_zero]
    intro h0
    rw [lintegral_eq_zero_iff (hkx x)] at h0
    have hF : ∀ᵐ q ∂lam, False := h0.mono fun q hq ↦ (hkpos (q⁻¹ • x)).ne' (by simpa using hq)
    exact NeZero.ne lam (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hF))
  · show ∫⁻ q, (k (q⁻¹ • r • x) : ℝ≥0∞) ∂lam = ∫⁻ q, (k (q⁻¹ • x) : ℝ≥0∞) ∂lam
    rw [← lintegral_mul_left_eq_self (μ := lam) (fun q ↦ (k (q⁻¹ • r • x) : ℝ≥0∞)) r]
    refine lintegral_congr fun q ↦ ?_
    simp only [smul_smul, mul_inv_rev, inv_mul_cancel_right]
  · rw [hI]
    calc ∫⁻ x, N x.1 * k x ∂ρ = ∫⁻ x, k x ∂(ρ.withDensity fun x ↦ N x.1) :=
          (lintegral_withDensity_eq_lintegral_mul _ hNfst hkm').symm
      _ < ∞ := hkint.trans ENNReal.one_lt_top

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- A positive invariant weight `H` with `∫ φ(s) H(s, t) ρ(ds dt) < ∞` for a positive `φ`
yields an invariant σ-finite measure on `S` equivalent to the first marginal of `ρ`. -/
theorem exists_invariant_base_of_weight (ρ : Measure (S × T)) [SFinite ρ]
    [SMulInvariantMeasure G (S × T) ρ] {φ : S → ℝ≥0∞} (hφm : Measurable φ)
    (hφpos : ∀ s, φ s ≠ 0) {H : S × T → ℝ≥0∞} (hHm : Measurable H) (hHpos : ∀ x, 0 < H x)
    (hHinv : ∀ (r : G) x, H (r • x) = H x) (hint : ∫⁻ x, φ x.1 * H x ∂ρ < ∞) :
    ∃ ν : Measure S, SigmaFinite ν ∧ SMulInvariantMeasure G S ν ∧ ν ≪ ρ.fst ∧ ρ.fst ≪ ν := by
  have hWinv : ∀ r : G, (ρ.withDensity H).map (r • ·) = ρ.withDensity H := by
    intro r
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    calc ∫⁻ x, f x ∂((ρ.withDensity H).map (r • ·))
        = ∫⁻ x, f (r • x) ∂(ρ.withDensity H) := lintegral_map hf (measurable_const_smul r)
      _ = ∫⁻ x, H x * f (r • x) ∂ρ :=
          lintegral_withDensity_eq_lintegral_mul _ hHm (hf.comp (measurable_const_smul r))
      _ = ∫⁻ x, H (r • x) * f (r • x) ∂ρ := lintegral_congr fun x ↦ by rw [hHinv]
      _ = ∫⁻ x, H x * f x ∂ρ := (measurePreserving_smul r ρ).lintegral_comp (hHm.mul hf)
      _ = ∫⁻ x, f x ∂(ρ.withDensity H) := (lintegral_withDensity_eq_lintegral_mul _ hHm hf).symm
  have hνinv : ∀ r : G, ((ρ.withDensity H).map Prod.fst).map (r • ·) =
      (ρ.withDensity H).map Prod.fst := by
    intro r
    rw [Measure.map_map (measurable_const_smul r) measurable_fst]
    conv_rhs => rw [← hWinv r, Measure.map_map measurable_fst (measurable_const_smul r)]
    rfl
  refine ⟨(ρ.withDensity H).map Prod.fst, ?_, ⟨fun c ↦ ?_⟩,
    (withDensity_absolutelyContinuous ρ H).map measurable_fst,
    (withDensity_absolutelyContinuous' hHm.aemeasurable
      (Eventually.of_forall fun x ↦ (hHpos x).ne')).map measurable_fst⟩
  · refine sigmaFinite_of_exists_pos_lintegral_lt_top _ φ hφm
      (fun s ↦ pos_iff_ne_zero.2 (hφpos s)) ?_
    calc ∫⁻ s, φ s ∂((ρ.withDensity H).map Prod.fst)
        = ∫⁻ x, φ x.1 ∂(ρ.withDensity H) := lintegral_map hφm measurable_fst
      _ = ∫⁻ x, H x * φ x.1 ∂ρ :=
          lintegral_withDensity_eq_lintegral_mul _ hHm (hφm.comp measurable_fst)
      _ = ∫⁻ x, φ x.1 * H x ∂ρ := lintegral_congr fun x ↦ mul_comm _ _
      _ < ∞ := hint
  · intro A hA
    rw [← Measure.map_apply (measurable_const_smul c) hA, hνinv c]

/-- The normalized orbit weights `W s q = g(q • s) / ∫ g(r • s) lam(dr)` of a proper action
([kallenberg2021], before Lemma 3.11): measurable, finite, of unit `lam`-integral, and shifted
by the modular function under right translation. -/
theorem exists_orbit_weight (lam : Measure G) [SigmaFinite lam]
    [lam.IsMulLeftInvariant] [NeZero lam] {g : S → ℝ≥0} (hg : lam.IsNormalizing g) :
    ∃ W : S → G → ℝ≥0∞, Measurable (Function.uncurry W) ∧ (∀ s, ∫⁻ q, W s q ∂lam = 1) ∧
      (∀ s q, W s q ≠ ∞) ∧
      (∀ (r : G) (s : S) (q : G), W s (q * r) = (lam.modularHom r : ℝ≥0∞) * W (r • s) q) := by
  obtain ⟨N, hNdef⟩ : ∃ N : S → ℝ≥0∞, N = fun s ↦ ∫⁻ q, (g (q • s) : ℝ≥0∞) ∂lam := ⟨_, rfl⟩
  have hNs : ∀ s, N s = ∫⁻ q, (g (q • s) : ℝ≥0∞) ∂lam := fun s ↦ by rw [hNdef]
  have hgq : Measurable fun p : G × S ↦ (g (p.1 • p.2) : ℝ≥0∞) :=
    (hg.measurable.comp (measurable_fst.smul measurable_snd)).coe_nnreal_ennreal
  have hN : Measurable N := by
    rw [hNdef]
    exact hgq.lintegral_prod_left'
  have hgs' : ∀ s, Measurable fun q : G ↦ (g (q • s) : ℝ≥0∞) := fun s ↦
    (hg.measurable.comp (measurable_smul_const s)).coe_nnreal_ennreal
  have hN0 : ∀ s, N s ≠ 0 := by
    intro s h0
    rw [hNs, lintegral_eq_zero_iff (hgs' s)] at h0
    have hF : ∀ᵐ q ∂lam, False := h0.mono fun q hq ↦ (hg.pos (q • s)).ne' (by simpa using hq)
    exact NeZero.ne lam (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hF))
  have hNt : ∀ s, N s ≠ ∞ := fun s ↦ by
    rw [hNs]
    exact (hg.lintegral_lt_top s).ne
  have hNr : ∀ (r : G) (s : S), N (r • s) = (lam.modularHom r : ℝ≥0∞) * N s := by
    intro r s
    rw [hNs, hNs]
    calc ∫⁻ q, (g (q • r • s) : ℝ≥0∞) ∂lam = ∫⁻ q, (g ((q * r) • s) : ℝ≥0∞) ∂lam := by
          simp only [mul_smul]
      _ = ∫⁻ q, (g (q • s) : ℝ≥0∞) ∂(lam.map (· * r)) :=
          (lintegral_map (hgs' s) (measurable_mul_const r)).symm
      _ = _ := by
          rw [lam.map_mul_right_eq_modularHom_smul r, ← Measure.coe_nnreal_smul,
            lintegral_smul_measure, smul_eq_mul]
  refine ⟨fun s q ↦ (N s)⁻¹ * g (q • s), ?_, fun s ↦ ?_, fun s q ↦ ?_, fun r s q ↦ ?_⟩
  · exact (hN.comp measurable_fst).inv.mul
      (hg.measurable.comp (measurable_snd.smul measurable_fst)).coe_nnreal_ennreal
  · change ∫⁻ q, (N s)⁻¹ * (g (q • s) : ℝ≥0∞) ∂lam = 1
    rw [lintegral_const_mul _ (hgs' s), ← hNs, ENNReal.inv_mul_cancel (hN0 s) (hNt s)]
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (hN0 s)) ENNReal.coe_ne_top
  · have hΔ0 : (lam.modularHom r : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.2 (lam.modularHom_pos r).ne'
    have hΔt : (lam.modularHom r : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    change (N s)⁻¹ * (g ((q * r) • s) : ℝ≥0∞) =
      (lam.modularHom r : ℝ≥0∞) * ((N (r • s))⁻¹ * (g (q • r • s) : ℝ≥0∞))
    rw [hNr, ENNReal.mul_inv (Or.inl hΔ0) (Or.inl hΔt), mul_smul]
    calc (N s)⁻¹ * (g (q • r • s) : ℝ≥0∞)
        = ((lam.modularHom r : ℝ≥0∞) * (lam.modularHom r : ℝ≥0∞)⁻¹) *
            ((N s)⁻¹ * (g (q • r • s) : ℝ≥0∞)) := by
          rw [ENNReal.mul_inv_cancel hΔ0 hΔt, one_mul]
      _ = _ := by ring

omit [MeasurableMul₂ G] in
/-- Orbit averaging of a kernel with a measurable finite weight `W`: the kernel
`s ↦ ∫ lam(dq) W s q (κ' (q • s)).map (q⁻¹ • ·)` exists and is s-finite. -/
theorem exists_orbit_average_kernel (lam : Measure G) [SFinite lam] (W : S → G → ℝ≥0∞)
    (hW : Measurable (Function.uncurry W)) (hWt : ∀ s q, W s q ≠ ∞)
    (κ' : Kernel S T) [IsSFiniteKernel κ'] :
    ∃ κ : Kernel S T, IsSFiniteKernel κ ∧ ∀ (s : S) (f : T → ℝ≥0∞), Measurable f →
      ∫⁻ t, f t ∂(κ s) = ∫⁻ q, W s q * ∫⁻ t, f (q⁻¹ • t) ∂(κ' (q • s)) ∂lam := by
  have hc : Measurable (fun p : S × G ↦ p.2 • p.1) := measurable_snd.smul measurable_fst
  have hm : Measurable (fun p : G × T ↦ p.1⁻¹ • p.2) := measurable_fst.inv.smul measurable_snd
  have hWs' : ∀ s, Measurable (W s) := fun s ↦ hW.comp measurable_prodMk_left
  have hWs : IsSFiniteKernel ((Kernel.const S lam).withDensity W) :=
    Kernel.IsSFiniteKernel.withDensity _ hWt
  obtain ⟨η, hηdef⟩ : ∃ η : Kernel (S × G) T, η = κ'.comap (fun p : S × G ↦ p.2 • p.1) hc :=
    ⟨_, rfl⟩
  have hηs : IsSFiniteKernel η := by
    rw [hηdef]
    infer_instance
  have hηapp : ∀ p : S × G, η p = κ' (p.2 • p.1) := fun p ↦ by
    rw [hηdef, Kernel.comap_apply]
  obtain ⟨κ, hκdef⟩ : ∃ κ : Kernel S T,
      κ = (((Kernel.const S lam).withDensity W) ⊗ₖ η).map (fun p : G × T ↦ p.1⁻¹ • p.2) :=
    ⟨_, rfl⟩
  have hκs : IsSFiniteKernel κ := by
    rw [hκdef]
    exact Kernel.IsSFiniteKernel.map _ _
  refine ⟨κ, hκs, fun s f hf ↦ ?_⟩
  have hF : Measurable fun p : (S × G) × T ↦ f (p.1.2⁻¹ • p.2) :=
    hf.comp (measurable_fst.snd.inv.smul measurable_snd)
  have hin : Measurable fun q : G ↦ ∫⁻ t, f (q⁻¹ • t) ∂(η (s, q)) :=
    (hF.lintegral_kernel_prod_right' (κ := η)).comp measurable_prodMk_left
  rw [hκdef, Kernel.map_apply _ hm, lintegral_map hf hm,
    Kernel.lintegral_compProd _ _ _ (f := fun p : G × T ↦ f (p.1⁻¹ • p.2)) (hf.comp hm),
    Kernel.withDensity_apply _ hW, Kernel.const_apply]
  refine (lintegral_withDensity_eq_lintegral_mul _ (hWs' s) hin).trans
    (lintegral_congr fun q ↦ ?_)
  change W s q * ∫⁻ t, f (q⁻¹ • t) ∂(η (s, q)) = W s q * ∫⁻ t, f (q⁻¹ • t) ∂(κ' (q • s))
  simp only [hηapp]

/-- The orbit average of `exists_orbit_average_kernel` is equivariant: the modular factors of
the right translation cancel between the weights and Haar measure. -/
theorem isEquivariant_of_orbit_average (lam : Measure G) [SigmaFinite lam]
    [lam.IsMulLeftInvariant] [NeZero lam] (W : S → G → ℝ≥0∞)
    (hW : Measurable (Function.uncurry W))
    (hWr : ∀ (r : G) (s : S) (q : G), W s (q * r) = (lam.modularHom r : ℝ≥0∞) * W (r • s) q)
    (κ' : Kernel S T) [IsSFiniteKernel κ'] (κ : Kernel S T)
    (hκf : ∀ (s : S) (f : T → ℝ≥0∞), Measurable f →
      ∫⁻ t, f t ∂(κ s) = ∫⁻ q, W s q * ∫⁻ t, f (q⁻¹ • t) ∂(κ' (q • s)) ∂lam) :
    κ.IsEquivariant G := by
  have hWs' : ∀ s, Measurable (W s) := fun s ↦ hW.comp measurable_prodMk_left
  have hΔ : ∀ (r : G) (F : G → ℝ≥0∞), Measurable F →
      ∫⁻ q, F (q * r) ∂lam = (lam.modularHom r : ℝ≥0∞) * ∫⁻ q, F q ∂lam := by
    intro r F hF
    rw [← lintegral_map hF (measurable_mul_const r), lam.map_mul_right_eq_modularHom_smul r,
      ← Measure.coe_nnreal_smul, lintegral_smul_measure, smul_eq_mul]
  intro r s
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hfr : Measurable fun t ↦ f (r • t) := hf.comp (measurable_const_smul r)
  rw [lintegral_map hf (measurable_const_smul r), hκf _ _ hf, hκf s _ hfr]
  have hΔ0 : (lam.modularHom r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (lam.modularHom_pos r).ne'
  have hΔt : (lam.modularHom r : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hI : Measurable fun p : G ↦ ∫⁻ t, f (r • p⁻¹ • t) ∂(κ' (p • s)) :=
    measurable_lintegral_kernel_comp κ' (measurable_smul_const s)
      (F := fun x : G × T ↦ f (r • x.1⁻¹ • x.2))
      (hf.comp ((measurable_fst.inv.smul measurable_snd).const_smul r))
  have hL : Measurable fun q : G ↦ W (r • s) q * ∫⁻ t, f (q⁻¹ • t) ∂(κ' (q • r • s)) :=
    (hWs' (r • s)).mul (measurable_lintegral_kernel_comp κ' (measurable_smul_const (r • s))
      (F := fun x : G × T ↦ f (x.1⁻¹ • x.2)) (hf.comp (measurable_fst.inv.smul measurable_snd)))
  have key := hΔ r (fun p ↦ W s p * ∫⁻ t, f (r • p⁻¹ • t) ∂(κ' (p • s))) ((hWs' s).mul hI)
  have hrw : ∀ q : G, W s (q * r) * ∫⁻ t, f (r • (q * r)⁻¹ • t) ∂(κ' ((q * r) • s)) =
      (lam.modularHom r : ℝ≥0∞) * (W (r • s) q * ∫⁻ t, f (q⁻¹ • t) ∂(κ' (q • r • s))) := by
    intro q
    have ht : ∀ t : T, r • (q * r)⁻¹ • t = q⁻¹ • t := fun t ↦ by
      rw [smul_smul, mul_inv_rev, mul_inv_cancel_left]
    rw [hWr, mul_smul, mul_assoc]
    simp only [ht]
  simp only [hrw] at key
  rw [lintegral_const_mul _ hL] at key
  exact (ENNReal.mul_right_inj hΔ0 hΔt).1 key

omit [MeasurableMul₂ G] in
/-- The orbit average of `exists_orbit_average_kernel`, for a weight of unit integral, has the
same composition product as the averaged kernel, for an invariant base `ν` and a jointly
invariant `ν ⊗ₘ κ'`. -/
theorem compProd_orbit_average (lam : Measure G) [SFinite lam] (W : S → G → ℝ≥0∞)
    (hW : Measurable (Function.uncurry W)) (hW1 : ∀ s, ∫⁻ q, W s q ∂lam = 1)
    (ν : Measure S) [SigmaFinite ν] [SMulInvariantMeasure G S ν]
    (κ' : Kernel S T) [IsSFiniteKernel κ'] [SMulInvariantMeasure G (S × T) (ν ⊗ₘ κ')]
    (κ : Kernel S T) [IsSFiniteKernel κ]
    (hκf : ∀ (s : S) (f : T → ℝ≥0∞), Measurable f →
      ∫⁻ t, f t ∂(κ s) = ∫⁻ q, W s q * ∫⁻ t, f (q⁻¹ • t) ∂(κ' (q • s)) ∂lam) :
    ν ⊗ₘ κ = ν ⊗ₘ κ' := by
  have hWs' : ∀ s, Measurable (W s) := fun s ↦ hW.comp measurable_prodMk_left
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hfs : ∀ s, Measurable fun t ↦ f (s, t) := fun s ↦ hf.comp measurable_prodMk_left
  have hF1 : Measurable fun x : (S × G) × T ↦ f (x.1.1, x.1.2⁻¹ • x.2) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.inv.smul measurable_snd))
  have hA1 : Measurable fun p : S × G ↦
      W p.1 p.2 * ∫⁻ t, f (p.1, p.2⁻¹ • t) ∂(κ' (p.2 • p.1)) :=
    hW.mul (measurable_lintegral_kernel_comp κ' (measurable_snd.smul measurable_fst) hF1)
  have hA2 : Measurable fun p : G × (S × T) ↦ W p.2.1 p.1 * f p.2 :=
    (hW.comp (measurable_snd.fst.prodMk measurable_fst)).mul (hf.comp measurable_snd)
  calc ∫⁻ x, f x ∂(ν ⊗ₘ κ) = ∫⁻ s, ∫⁻ t, f (s, t) ∂(κ s) ∂ν := Measure.lintegral_compProd hf
    _ = ∫⁻ s, ∫⁻ q, W s q * ∫⁻ t, f (s, q⁻¹ • t) ∂(κ' (q • s)) ∂lam ∂ν :=
        lintegral_congr fun s ↦ hκf s _ (hfs s)
    _ = ∫⁻ q, ∫⁻ s, W s q * ∫⁻ t, f (s, q⁻¹ • t) ∂(κ' (q • s)) ∂ν ∂lam :=
        lintegral_lintegral_swap (by exact hA1.aemeasurable)
    _ = ∫⁻ q, ∫⁻ s, W (q⁻¹ • s) q * ∫⁻ t, f (q⁻¹ • s, q⁻¹ • t) ∂(κ' s) ∂ν ∂lam := by
        refine lintegral_congr fun q ↦ ?_
        have hGq : Measurable fun s ↦ W s q * ∫⁻ t, f (s, q⁻¹ • t) ∂(κ' (q • s)) :=
          hA1.comp measurable_prodMk_right
        rw [← (measurePreserving_smul q⁻¹ ν).lintegral_comp hGq]
        simp only [smul_inv_smul]
    _ = ∫⁻ q, ∫⁻ x, W (q⁻¹ • x.1) q * f (q⁻¹ • x) ∂(ν ⊗ₘ κ') ∂lam := by
        refine lintegral_congr fun q ↦ ?_
        have hq : Measurable fun x : S × T ↦ W (q⁻¹ • x.1) q * f (q⁻¹ • x) :=
          (hW.comp ((measurable_fst.const_smul q⁻¹).prodMk measurable_const)).mul
            (hf.comp (measurable_const_smul q⁻¹))
        rw [Measure.lintegral_compProd hq]
        refine lintegral_congr fun s ↦ ?_
        exact (lintegral_const_mul _ (hf.comp (measurable_const.prodMk
          (measurable_const_smul q⁻¹)))).symm
    _ = ∫⁻ q, ∫⁻ x, W x.1 q * f x ∂(ν ⊗ₘ κ') ∂lam := by
        refine lintegral_congr fun q ↦ ?_
        have hWx : Measurable fun x : S × T ↦ W x.1 q * f x :=
          ((hW.comp measurable_prodMk_right).comp measurable_fst).mul hf
        exact (measurePreserving_smul q⁻¹ (ν ⊗ₘ κ')).lintegral_comp hWx
    _ = ∫⁻ x, ∫⁻ q, W x.1 q * f x ∂lam ∂(ν ⊗ₘ κ') :=
        lintegral_lintegral_swap (by exact hA2.aemeasurable)
    _ = ∫⁻ x, f x ∂(ν ⊗ₘ κ') := lintegral_congr fun x ↦ by
        rw [lintegral_mul_const _ (hWs' x.1), hW1, one_mul]

/-- Averaging a disintegration kernel along orbits with normalized weights
`q ↦ g(q • s) / ∫ g(r • s) lam(dr)` produces an everywhere equivariant kernel with the same
composition product, for an invariant base `ν` and a jointly invariant `ν ⊗ₘ κ'`. -/
theorem exists_equivariant_average (lam : Measure G) [SigmaFinite lam]
    [lam.IsMulLeftInvariant] [NeZero lam] {g : S → ℝ≥0} (hg : lam.IsNormalizing g)
    (ν : Measure S) [SigmaFinite ν] [SMulInvariantMeasure G S ν]
    (κ' : Kernel S T) [IsSFiniteKernel κ'] [SMulInvariantMeasure G (S × T) (ν ⊗ₘ κ')] :
    ∃ κ : Kernel S T, IsSFiniteKernel κ ∧ κ.IsEquivariant G ∧ ν ⊗ₘ κ = ν ⊗ₘ κ' := by
  obtain ⟨W, hW, hW1, hWt, hWr⟩ := exists_orbit_weight lam hg
  obtain ⟨κ, hκs, hκf⟩ := exists_orbit_average_kernel lam W hW hWt κ'
  exact ⟨κ, hκs, isEquivariant_of_orbit_average lam W hW hWr κ' κ hκf,
    compProd_orbit_average lam W hW hW1 ν κ' κ hκf⟩

omit [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSMul₂ G S] in
/-- Restricting an equivariant kernel to the strictly invariant set where a positive invariant
weight is row-integrable gives a jointly σ-finite equivariant kernel with the same composition
product, provided the weight is integrable against the product (up to a positive factor). -/
theorem exists_jointlySigmaFinite_restrict (ν : Measure S) [SFinite ν] (κ : Kernel S T)
    [IsSFiniteKernel κ] (hκe : κ.IsEquivariant G) {H : S × T → ℝ≥0∞} (hHm : Measurable H)
    (hHpos : ∀ x, 0 < H x) (hHinv : ∀ (r : G) x, H (r • x) = H x) {φ : S → ℝ≥0∞}
    (hφm : Measurable φ) (hφpos : ∀ s, φ s ≠ 0) (hint : ∫⁻ x, φ x.1 * H x ∂(ν ⊗ₘ κ) < ∞) :
    ∃ κ₁ : Kernel S T, IsSFiniteKernel κ₁ ∧ Kernel.IsJointlySigmaFinite κ₁ ∧
      κ₁.IsEquivariant G ∧ ν ⊗ₘ κ₁ = ν ⊗ₘ κ := by
  let Φ : S → ℝ≥0∞ := fun s ↦ ∫⁻ t, H (s, t) ∂(κ s)
  have hΦm : Measurable Φ := hHm.lintegral_kernel_prod_right'
  let A : Set S := {s | Φ s < ∞}
  have hA : MeasurableSet A := measurableSet_lt hΦm measurable_const
  have hΦinv : ∀ (r : G) s, Φ (r • s) = Φ s := by
    intro r s
    change ∫⁻ t, H (r • s, t) ∂(κ (r • s)) = ∫⁻ t, H (s, t) ∂(κ s)
    rw [hκe r s, lintegral_map (f := fun t ↦ H (r • s, t)) (hHm.comp measurable_prodMk_left)
      (measurable_const_smul r)]
    exact lintegral_congr fun t ↦ hHinv r (s, t)
  have hAinv : ∀ (r : G) s, r • s ∈ A ↔ s ∈ A := fun r s ↦ by
    change Φ (r • s) < ∞ ↔ Φ s < ∞
    rw [hΦinv]
  have hind : ∀ (r : G) s, A.indicator (1 : S → ℝ≥0∞) (r • s) = A.indicator 1 s := by
    intro r s
    by_cases hs : s ∈ A
    · simp only [Set.indicator_of_mem hs, Set.indicator_of_mem ((hAinv r s).2 hs), Pi.one_apply]
    · simp only [Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (fun h ↦ hs ((hAinv r s).1 h))]
  let k : S → T → ℝ≥0∞ := fun s _ ↦ A.indicator 1 s
  have hkm : Measurable (Function.uncurry k) := (measurable_one.indicator hA).comp measurable_fst
  have hκ₁s : IsSFiniteKernel (κ.withDensity k) := by
    refine Kernel.IsSFiniteKernel.withDensity _ fun s _ ↦ ?_
    by_cases hs : s ∈ A
    · simp only [k, Set.indicator_of_mem hs, Pi.one_apply]
      exact ENNReal.one_ne_top
    · simp only [k, Set.indicator_of_notMem hs]
      exact ENNReal.zero_ne_top
  have hrow : ∀ s, (κ.withDensity k) s = A.indicator 1 s • κ s := fun s ↦ by
    rw [Kernel.withDensity_apply _ hkm]
    exact withDensity_const _
  have hae : ∀ᵐ s ∂ν, s ∈ A := by
    have h1 : ∫⁻ s, φ s * Φ s ∂ν < ∞ := by
      rw [Measure.lintegral_compProd (f := fun x ↦ φ x.1 * H x)
        ((hφm.comp measurable_fst).mul hHm)] at hint
      refine lt_of_eq_of_lt (lintegral_congr fun s ↦ ?_) hint
      exact (lintegral_const_mul _ (hHm.comp measurable_prodMk_left)).symm
    filter_upwards [ae_lt_top (hφm.mul hΦm) h1.ne] with s hs
    change Φ s < ∞
    exact lt_top_iff_ne_top.2 fun h ↦ hs.ne (by
      change φ s * Φ s = ∞
      rw [h, ENNReal.mul_top (hφpos s)])
  refine ⟨κ.withDensity k, hκ₁s, ⟨H, hHm, hHpos, fun s ↦ ?_⟩, fun r s ↦ ?_, ?_⟩
  · rw [hrow, lintegral_smul_measure, smul_eq_mul]
    by_cases hs : s ∈ A
    · rw [Set.indicator_of_mem hs, Pi.one_apply, one_mul]
      exact hs
    · rw [Set.indicator_of_notMem hs, zero_mul]
      exact ENNReal.zero_lt_top
  · rw [hrow, hrow, hind, hκe r s, Measure.map_smul _ (measurable_const_smul r).aemeasurable]
  · refine compProd_congr_of_ae (hae.mono fun s hs ↦ ?_)
    rw [hrow, Set.indicator_of_mem hs, Pi.one_apply, one_smul]

/-- [kallenberg2021], Theorem 3.14 (i), modified statement: for a proper action, a σ-finite jointly
invariant `ρ` on `S × T` disintegrates as `ν ⊗ₘ κ` with `ν` invariant, σ-finite and equivalent to
the first marginal, and `κ` s-finite, jointly σ-finite and equivariant. -/
theorem exists_invariant_disintegration_of_proper [StandardBorelSpace T]
    (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam]
    (hproper : lam.HasNormalizing S) (ρ : Measure (S × T)) [SigmaFinite ρ]
    [SMulInvariantMeasure G (S × T) ρ] :
    ∃ (ν : Measure S) (κ : Kernel S T), SigmaFinite ν ∧ SMulInvariantMeasure G S ν ∧
      (ν ≪ ρ.fst ∧ ρ.fst ≪ ν) ∧ IsSFiniteKernel κ ∧ Kernel.IsJointlySigmaFinite κ ∧
      κ.IsEquivariant G ∧ ρ = ν ⊗ₘ κ := by
  obtain ⟨g, hg⟩ := hproper
  have hgm : Measurable fun s ↦ (g s : ℝ≥0∞) := hg.measurable.coe_nnreal_ennreal
  have hgpos : ∀ s, (g s : ℝ≥0∞) ≠ 0 := fun s ↦ ENNReal.coe_ne_zero.2 (hg.pos s).ne'
  obtain ⟨H, hHm, hHpos, hHinv, hHint⟩ := exists_invariant_weight lam ρ hg
  obtain ⟨ν, hνσ, hνinv, hνρ, hρν⟩ :=
    exists_invariant_base_of_weight (G := G) ρ hgm hgpos hHm hHpos hHinv hHint
  obtain ⟨κ', hκ's, -, hρκ'⟩ := exists_compProd_eq_of_fst_ac ρ ν hρν
  have : SMulInvariantMeasure G (S × T) (ν ⊗ₘ κ') := by
    rw [← hρκ']
    infer_instance
  obtain ⟨κ, hκs, hκe, hκκ'⟩ := exists_equivariant_average lam hg ν κ'
  obtain ⟨κ₁, hκ₁s, hκ₁j, hκ₁e, hκ₁κ⟩ := exists_jointlySigmaFinite_restrict ν κ hκe hHm hHpos
    hHinv hgm hgpos (by rw [hκκ', ← hρκ']; exact hHint)
  refine ⟨ν, κ₁, hνσ, hνinv, ⟨hνρ, hρν⟩, hκ₁s, hκ₁j, hκ₁e, ?_⟩
  rw [hκ₁κ, hκκ', ← hρκ']

end Proper

section Generated

variable {G S T : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
  [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T]

omit [MeasurableMul₂ G] in
/-- The generating product measure of a repeated invariant disintegration is recovered from the
repeated product by any weight of unit integral, as in [kallenberg2021], Corollary 3.15 (iii). -/
theorem lintegral_compProd_generated (lam : Measure G) [SFinite lam] (ν₀ : Measure S)
    [SFinite ν₀] (μ₀ : Kernel S T) [IsSFiniteKernel μ₀] (ν : Kernel G S) [IsSFiniteKernel ν]
    (μ : Kernel (G × S) T) [IsSFiniteKernel μ] (hν : ∀ r, ν r = ν₀.map (r • ·))
    (hμ : ∀ r s, μ (r, s) = (μ₀ (r⁻¹ • s)).map (r • ·)) {h : G → ℝ≥0∞} (hh : Measurable h)
    (h1 : ∫⁻ r, h r ∂lam = 1) {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(ν₀ ⊗ₘ μ₀) = ∫⁻ x : (G × S) × T,
      h x.1.1 * f (x.1.1⁻¹ • x.1.2, x.1.1⁻¹ • x.2) ∂((lam ⊗ₘ ν) ⊗ₘ μ) := by
  have hF : Measurable fun x : (G × S) × T ↦ h x.1.1 * f (x.1.1⁻¹ • x.1.2, x.1.1⁻¹ • x.2) :=
    (hh.comp measurable_fst.fst).mul (hf.comp ((measurable_fst.fst.inv.smul measurable_fst.snd).prodMk
      (measurable_fst.fst.inv.smul measurable_snd)))
  have hG : Measurable fun s' ↦ ∫⁻ t, f (s', t) ∂(μ₀ s') := hf.lintegral_kernel_prod_right'
  have hC : ∫⁻ x, f x ∂(ν₀ ⊗ₘ μ₀) = ∫⁻ s', ∫⁻ t, f (s', t) ∂(μ₀ s') ∂ν₀ :=
    Measure.lintegral_compProd hf
  have hinner : ∀ (r : G) (s : S), ∫⁻ t, h r * f (r⁻¹ • s, r⁻¹ • t) ∂(μ (r, s)) =
      h r * ∫⁻ t, f (r⁻¹ • s, t) ∂(μ₀ (r⁻¹ • s)) := by
    intro r s
    rw [lintegral_const_mul (f := fun t ↦ f (r⁻¹ • s, r⁻¹ • t)) _
      (hf.comp (measurable_const.prodMk (measurable_const_smul _))), hμ,
      lintegral_map (f := fun t ↦ f (r⁻¹ • s, r⁻¹ • t))
        (hf.comp (measurable_const.prodMk (measurable_const_smul _))) (measurable_const_smul r)]
    simp only [inv_smul_smul]
  have hmid : ∀ r : G, ∫⁻ s, ∫⁻ t, h r * f (r⁻¹ • s, r⁻¹ • t) ∂(μ (r, s)) ∂(ν r) =
      h r * ∫⁻ x, f x ∂(ν₀ ⊗ₘ μ₀) := by
    intro r
    calc ∫⁻ s, ∫⁻ t, h r * f (r⁻¹ • s, r⁻¹ • t) ∂(μ (r, s)) ∂(ν r)
        = ∫⁻ s, h r * ∫⁻ t, f (r⁻¹ • s, t) ∂(μ₀ (r⁻¹ • s)) ∂(ν r) :=
          lintegral_congr fun s ↦ hinner r s
      _ = ∫⁻ s, h r * ∫⁻ t, f (s, t) ∂(μ₀ s) ∂ν₀ := by
          rw [hν, lintegral_map (f := fun s ↦ h r * ∫⁻ t, f (r⁻¹ • s, t) ∂(μ₀ (r⁻¹ • s)))
            ((hG.comp (measurable_const_smul _)).const_mul _) (measurable_const_smul r)]
          simp only [inv_smul_smul]
      _ = h r * ∫⁻ x, f x ∂(ν₀ ⊗ₘ μ₀) := by rw [lintegral_const_mul _ hG, hC]
  rw [Measure.lintegral_compProd hF, Measure.lintegral_compProd hF.lintegral_kernel_prod_right']
  calc ∫⁻ x, f x ∂(ν₀ ⊗ₘ μ₀) = ∫⁻ r, h r * ∫⁻ x, f x ∂(ν₀ ⊗ₘ μ₀) ∂lam := by
        rw [lintegral_mul_const _ hh, h1, one_mul]
    _ = _ := lintegral_congr fun r ↦ (hmid r).symm

end Generated

end Kallenberg.Internal.Measure
