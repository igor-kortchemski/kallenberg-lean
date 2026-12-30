/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.BridgePartitions
public import Kallenberg.Internal.Exchangeability.BridgeMomentChecks
public import Kallenberg.Internal.Exchangeability.BridgeJumpPaths
public import Kallenberg.Internal.Exchangeability.BridgeJumpCharacteristics
public import Kallenberg.Internal.Exchangeability.BridgeJumpCoefficients
public import Kallenberg.Internal.Exchangeability.ScalarBridgeRepresentation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Kallenberg.Conditioning.Disintegration

/-! # Auxiliary results: the law of the process of formula (11) and the law of its coefficients

* `identDistrib_iff_identDistrib_prodMk_bridgeJumpMeasure`: the law of the process is determined by
  that of `(α, ν)`, for the measure `ν` of formula (12), and conversely. The pair `(α, ν)` is a
  measurable function of the path. In the other direction, the characteristic functions of the
  increments are the integrals of functions of `(α, ν)`: the measure `ν` determines `σ²` and the
  nonzero jumps, up to their order. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### Measurability of the scalar characteristic function -/

private lemma measurable_bridgeJumpCharFunReal {κ : Type*} [Fintype κ] (p u : κ → ℝ) :
    Measurable fun c : ℝ × ℝ × (ℕ → ℝ) ↦
      bridgeJumpCharFunReal p u c.1 c.2.1 c.2.2 := by
  unfold bridgeJumpCharFunReal
  have h1 : Measurable fun c : ℝ × ℝ × (ℕ → ℝ) =>
      Complex.exp (Complex.I * (((∑ k, p k * u k) * c.1 : ℝ) : ℂ)) := by
    refine Complex.continuous_exp.measurable.comp ?_
    refine measurable_const.mul ?_
    exact Complex.ofRealCLM.measurable.comp (measurable_const.mul measurable_fst)
  have h2 : Measurable fun c : ℝ × ℝ × (ℕ → ℝ) =>
      Complex.exp ((-(1 / 2) * (c.2.1 ^ 2 * ∑ k, p k * (u k - ∑ l, p l * u l) ^ 2) : ℝ) : ℂ) := by
    refine Complex.continuous_exp.measurable.comp ?_
    refine Complex.ofRealCLM.measurable.comp ?_
    exact measurable_const.mul (((measurable_fst.comp measurable_snd).pow_const 2).mul measurable_const)
  have h3 : Measurable fun c : ℝ × ℝ × (ℕ → ℝ) =>
      ∏' j, ∑ k, (p k : ℂ) * Complex.exp (Complex.I * (((u k - ∑ l, p l * u l) * c.2.2 j : ℝ) : ℂ)) := by
    refine Measurable.tprod fun j => ?_
    refine Finset.measurable_sum _ fun k _ => measurable_const.mul ?_
    refine Complex.continuous_exp.measurable.comp ?_
    refine measurable_const.mul ?_
    refine Complex.ofRealCLM.measurable.comp ?_
    exact measurable_const.mul ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
  have h := (h1.mul h2).mul h3
  convert h using 1

/-! ### The value of the characteristic function depends only on the jump measure -/

private lemma finite_fiber_of_summable_sq {b : ℕ → ℝ} (hb : Summable fun j ↦ b j ^ 2)
    {x : ℝ} (hx : x ≠ 0) : Set.Finite {j : ℕ | b j = x} := by
  have hsq : Tendsto (fun j ↦ b j ^ 2) atTop (𝓝 0) := hb.tendsto_atTop_zero
  have hnorm : Tendsto (fun j ↦ |b j|) atTop (𝓝 0) := by
    have h : Tendsto (fun j ↦ Real.sqrt (b j ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.tendsto 0 |>.comp hsq
    simpa [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h
  have hxpos : 0 < |x| := abs_pos.mpr hx
  have hev : ∀ᶠ j in atTop, |b j| < |x| / 2 :=
    hnorm.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine (Set.finite_Iio N).subset ?_
  intro j hj
  simp only [Set.mem_ofPred_eq] at hj
  by_contra hge
  have hle : N ≤ j := not_lt.1 hge
  have hlt := hN j hle
  rw [hj] at hlt
  linarith

private lemma exists_equiv_of_bridgeJumpMeasure_eq {s s' : ℝ} {b b' : ℕ → ℝ}
    (hb : Summable fun j ↦ b j ^ 2) (hb' : Summable fun j ↦ b' j ^ 2)
    (hν : bridgeJumpMeasure s b = bridgeJumpMeasure s' b') :
    ∃ e : {j : ℕ // b j ≠ 0} ≃ {j : ℕ // b' j ≠ 0}, ∀ j, b' (e j) = b j := by
  classical
  let S : Set ℝ := {x | x ≠ 0 ∧ ∃ j, b j = x}
  have hcard_encard (x : ℝ) (hx : x ≠ 0) :
      Set.encard {j : ℕ | b j = x} = Set.encard {j : ℕ | b' j = x} := by
    have hx1 := (bridgeJumpMeasure_singleton_and_univ s b).2.1 x hx
    have hx2 := (bridgeJumpMeasure_singleton_and_univ s' b').2.1 x hx
    have hmeas : bridgeJumpMeasure s b {x} = bridgeJumpMeasure s' b' {x} := by rw [hν]
    rw [hx1, hx2] at hmeas
    have hc0 : ENNReal.ofReal (x ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      nlinarith [sq_pos_of_ne_zero hx]
    have hctop : ENNReal.ofReal (x ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    exact ENat.toENNReal_inj.mp ((ENNReal.mul_right_inj hc0 hctop).mp hmeas)
  have hsupport (x : ℝ) (hx : x ≠ 0) : (∃ j, b j = x) ↔ ∃ j, b' j = x := by
    have hc := hcard_encard x hx
    constructor
    · intro hex
      have hne : Set.encard {j : ℕ | b j = x} ≠ 0 := by
        rw [Set.encard_ne_zero]
        rcases hex with ⟨j, hj⟩
        exact ⟨j, hj⟩
      have hne' : Set.encard {j : ℕ | b' j = x} ≠ 0 := hc ▸ hne
      rcases Set.encard_ne_zero.mp hne' with ⟨j, hj⟩
      exact ⟨j, hj⟩
    · intro hex
      have hne : Set.encard {j : ℕ | b' j = x} ≠ 0 := by
        rw [Set.encard_ne_zero]
        rcases hex with ⟨j, hj⟩
        exact ⟨j, hj⟩
      have hne' : Set.encard {j : ℕ | b j = x} ≠ 0 := hc.symm ▸ hne
      rcases Set.encard_ne_zero.mp hne' with ⟨j, hj⟩
      exact ⟨j, hj⟩
  have hfinb (x : ℝ) (hx : x ≠ 0) : Set.Finite {j : ℕ | b j = x} :=
    finite_fiber_of_summable_sq hb hx
  have hfinb' (x : ℝ) (hx : x ≠ 0) : Set.Finite {j : ℕ | b' j = x} :=
    finite_fiber_of_summable_sq hb' hx
  have hefiber (x : S) : {j : ℕ // b j = x.1} ≃ {j : ℕ // b' j = x.1} := by
    let Fb := (hfinb x.1 x.2.1).toFinset
    let Fb' := (hfinb' x.1 x.2.1).toFinset
    have hFb : Fb.card = Fb'.card := by
      have hc := hcard_encard x.1 x.2.1
      rw [(hfinb x.1 x.2.1).encard_eq_coe_toFinset_card,
        (hfinb' x.1 x.2.1).encard_eq_coe_toFinset_card] at hc
      exact_mod_cast hc
    let ef : {j : ℕ // b j = x.1} ≃ Fb :=
      { toFun := fun j => ⟨j.1, (hfinb x.1 x.2.1).mem_toFinset.mpr j.2⟩
        invFun := fun k => ⟨k.1, (hfinb x.1 x.2.1).mem_toFinset.mp k.2⟩
        left_inv := by rintro ⟨j, hj⟩; rfl
        right_inv := by rintro ⟨k, hk⟩; rfl }
    let ef' : {j : ℕ // b' j = x.1} ≃ Fb' :=
      { toFun := fun j => ⟨j.1, (hfinb' x.1 x.2.1).mem_toFinset.mpr j.2⟩
        invFun := fun k => ⟨k.1, (hfinb' x.1 x.2.1).mem_toFinset.mp k.2⟩
        left_inv := by rintro ⟨j, hj⟩; rfl
        right_inv := by rintro ⟨k, hk⟩; rfl }
    let e1 : Fin Fb.card ≃ Fb := (Finset.orderIsoOfFin Fb rfl).toEquiv
    let e2 : Fin Fb.card ≃ Fb' := (Finset.orderIsoOfFin Fb' hFb.symm).toEquiv
    exact ef.trans (e1.symm.trans (e2.trans ef'.symm))
  let eSigma : (Σ x : S, {j : ℕ // b j = x.1}) ≃ {j : ℕ // b j ≠ 0} :=
    { toFun := fun p => ⟨p.2.1, by
        have h := p.2.2
        have hx := p.1.2.1
        rw [h]
        exact hx⟩
      invFun := fun j => ⟨⟨b j.1, j.2, ⟨j.1, rfl⟩⟩, ⟨j.1, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨x, hx0, hxex⟩, j, hj⟩
        have hne : b j ≠ 0 := by rw [hj]; exact hx0
        have hx : (⟨b j, hne, ⟨j, rfl⟩⟩ : S) = ⟨x, hx0, hxex⟩ := Subtype.ext hj
        cases hx
        rfl
      right_inv := fun j => rfl }
  let eSigma' : (Σ x : S, {j : ℕ // b' j = x.1}) ≃ {j : ℕ // b' j ≠ 0} :=
    { toFun := fun p => ⟨p.2.1, by
        have h := p.2.2
        have hx := p.1.2.1
        rw [h]
        exact hx⟩
      invFun := fun j => ⟨⟨b' j.1, j.2, (hsupport (b' j.1) j.2).mpr ⟨j.1, rfl⟩⟩, ⟨j.1, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨x, hx0, hxex⟩, j, hj⟩
        have hne : b' j ≠ 0 := by rw [hj]; exact hx0
        have hx : (⟨b' j, hne, (hsupport (b' j) hne).mpr ⟨j, rfl⟩⟩ : S) = ⟨x, hx0, hxex⟩ :=
          Subtype.ext hj
        cases hx
        rfl
      right_inv := fun j => rfl }
  let e : {j : ℕ // b j ≠ 0} ≃ {j : ℕ // b' j ≠ 0} :=
    eSigma.symm.trans ((Equiv.sigmaCongrRight hefiber).trans eSigma')
  have he (j : {j : ℕ // b j ≠ 0}) : b' (e j) = b j := by
    let p : (Σ x : S, {j : ℕ // b' j = x.1}) :=
      Equiv.sigmaCongrRight hefiber (eSigma.symm j)
    have hp1 : p.1.1 = b j := by
      change (eSigma.symm j).1.1 = b j
      rfl
    have hej : (e j).1 = p.2.1 := by
      change (eSigma' (Equiv.sigmaCongrRight hefiber (eSigma.symm j))).1 = p.2.1
      rfl
    rw [hej, p.2.2]
    exact hp1
  exact ⟨e, fun j => he j⟩

private lemma bridgeJumpCharFunReal_eq_of_bridgeJumpMeasure_eq {κ : Type*} [Fintype κ]
    {p u : κ → ℝ} (hp1 : ∑ k, p k = 1) {a a' s s' : ℝ} {b b' : ℕ → ℝ}
    (hb : Summable fun j ↦ b j ^ 2) (hb' : Summable fun j ↦ b' j ^ 2)
    (ha : a = a') (hν : bridgeJumpMeasure s b = bridgeJumpMeasure s' b') :
    bridgeJumpCharFunReal p u a s b = bridgeJumpCharFunReal p u a' s' b' := by
  have hs2 : s ^ 2 = s' ^ 2 := by
    have h0 := (bridgeJumpMeasure_singleton_and_univ s b).1
    have h0' := (bridgeJumpMeasure_singleton_and_univ s' b').1
    have hm : bridgeJumpMeasure s b {0} = bridgeJumpMeasure s' b' {0} := by rw [hν]
    rw [h0, h0'] at hm
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg s) (sq_nonneg s')).mp hm
  obtain ⟨e, he⟩ := exists_equiv_of_bridgeJumpMeasure_eq hb hb' hν
  let g : ℝ → ℂ := fun x => ∑ k, (p k : ℂ) * Complex.exp (Complex.I * (((u k - ∑ l, p l * u l) * x : ℝ) : ℂ))
  have hg0 : g 0 = 1 := by
    simp only [g, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [← Complex.ofReal_sum]
    exact_mod_cast hp1
  have hsub : Function.mulSupport (fun j : ℕ => g (b j)) ⊆ {j : ℕ | b j ≠ 0} := by
    intro j hj
    by_contra h0
    simp only [Set.mem_ofPred_eq, not_not] at h0
    have hgj : g (b j) = 1 := by rw [h0, hg0]
    exact hj (by simp [hgj])
  have ht1 : ∏' j : ℕ, g (b j) = ∏' j : {j : ℕ // b j ≠ 0}, g (b j) :=
    (tprod_subtype_eq_of_mulSupport_subset hsub).symm
  have ht2 : ∏' j : {j : ℕ // b j ≠ 0}, g (b j) =
      ∏' j : {j : ℕ // b' j ≠ 0}, g (b' j) := by
    calc ∏' j : {j : ℕ // b j ≠ 0}, g (b j)
        = ∏' j : {j : ℕ // b j ≠ 0}, g (b' (e j)) := by
            refine tprod_congr fun j => ?_
            rw [he j]
      _ = ∏' j : {j : ℕ // b' j ≠ 0}, g (b' j) := e.tprod_eq (fun j => g (b' j))
  have hsub' : Function.mulSupport (fun j : ℕ => g (b' j)) ⊆ {j : ℕ | b' j ≠ 0} := by
    intro j hj
    by_contra h0
    simp only [Set.mem_ofPred_eq, not_not] at h0
    have hgj : g (b' j) = 1 := by rw [h0, hg0]
    exact hj (by simp [hgj])
  have ht3 : ∏' j : ℕ, g (b' j) = ∏' j : {j : ℕ // b' j ≠ 0}, g (b' j) :=
    (tprod_subtype_eq_of_mulSupport_subset hsub').symm
  have htprod : (∏' j : ℕ, g (b j)) = (∏' j : ℕ, g (b' j)) := by
    rw [ht1, ht2, ← ht3]
  simp only [bridgeJumpCharFunReal, g, ha, hs2, htprod]

/-! ### Finiteness from a finite jump measure, and measure equality from half-lines -/

private lemma summable_sq_of_bridgeJumpMeasure_measure_univ_lt_top {s : ℝ} {b : ℕ → ℝ}
    (h : bridgeJumpMeasure s b Set.univ < ⊤) : Summable fun j ↦ b j ^ 2 := by
  have huniv := (bridgeJumpMeasure_singleton_and_univ s b).2.2
  rw [huniv] at h
  have htsum : (∑' j, ENNReal.ofReal (b j ^ 2)) < ⊤ :=
    lt_of_le_of_lt (le_add_of_nonneg_left (by positivity : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (s ^ 2))) h
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal htsum.ne

private lemma measure_eq_of_forall_Iic_rat {μ ν : Measure ℝ} (hμ : μ Set.univ < ⊤)
    (h : ∀ r : ℚ, μ (Set.Iic (r : ℝ)) = ν (Set.Iic (r : ℝ))) : μ = ν := by
  let C : Set (Set ℝ) := ⋃ r : ℚ, {Set.Iic (r : ℝ)}
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom C := by
    have hb : (inferInstance : MeasurableSpace ℝ) = borel ℝ := BorelSpace.measurable_eq
    rw [hb, Real.borel_eq_generateFrom_Iic_rat]
  have hC : IsPiSystem C := by
    intro s hs t ht hne
    simp only [C, Set.mem_iUnion, Set.mem_singleton_iff] at hs ht ⊢
    rcases hs with ⟨a, rfl⟩
    rcases ht with ⟨b, rfl⟩
    refine ⟨min a b, ?_⟩
    ext x
    simp only [Set.mem_Iic, Set.mem_inter_iff, Rat.cast_min]
    exact le_min_iff.symm
  let B : ℕ → Set ℝ := fun n => Set.Iic ((n : ℚ) : ℝ)
  have h1B : ⋃ n, B n = Set.univ := by
    ext x
    simp only [B, Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge x
    refine ⟨n, ?_⟩
    simpa using hn
  have h2B : ∀ n, B n ∈ C := fun n => by
    simp only [C, B, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨(n : ℚ), rfl⟩
  have hμB : ∀ n, μ (B n) ≠ ⊤ := fun n => by
    have hle : μ (B n) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
    exact ne_of_lt (lt_of_le_of_lt hle hμ)
  have heq : ∀ s ∈ C, μ s = ν s := by
    rintro s hs
    simp only [C, Set.mem_iUnion, Set.mem_singleton_iff] at hs
    rcases hs with ⟨r, rfl⟩
    exact h r
  exact Measure.ext_of_generateFrom_of_iUnion C B hgen hC h1B h2B hμB heq

/-! ### A measurable version of a represented path -/

private lemma exists_measurable_isBridgeJumpRepresentation_ae_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : I → Ω → ℝ} {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ}
    {τ : ℕ → Ω → I} (h : IsBridgeJumpRepresentation X α σ β B τ P) :
    ∃ Z : I → Ω → ℝ, (∀ t, Measurable (Z t)) ∧ IsBridgeJumpRepresentation Z α σ β B τ P ∧
      (fun ω t ↦ Z t ω) =ᵐ[P] fun ω t ↦ X t ω := by
  obtain ⟨Z, hZm, -, hZ⟩ := exists_isCadlag_isBridgeJumpRepresentation_of_isBridgeJumpSystem h.toIsBridgeJumpSystem
  refine ⟨Z, hZm, hZ, ?_⟩
  filter_upwards [h.ae_tendstoUniformly, hZ.ae_tendstoUniformly] with ω hXω hZω
  exact funext fun t ↦ tendsto_nhds_unique (hZω.tendsto_at t) (hXω.tendsto_at t)

/-! ### Integrals of the characteristic function from the law of `(α, ν)` -/

private lemma integral_bridgeJumpCharFunReal_eq_of_identDistrib {κ : Type*} [Fintype κ]
    {p u : κ → ℝ} (hp1 : ∑ k, p k = 1)
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : I → Ω → ℝ} {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ} {τ : ℕ → Ω → I}
    (hX : IsBridgeJumpRepresentation X α σ β B τ P)
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁}
    {X₁ : I → Ω₁ → ℝ} {α₁ σ₁ : Ω₁ → ℝ} {β₁ : ℕ → Ω₁ → ℝ} {B₁ : I → Ω₁ → ℝ} {τ₁ : ℕ → Ω₁ → I}
    (hX₁ : IsBridgeJumpRepresentation X₁ α₁ σ₁ β₁ B₁ τ₁ P₁)
    (hId : IdentDistrib (fun ω ↦ (α ω, bridgeJumpMeasure (σ ω) fun j ↦ β j ω))
      (fun ω ↦ (α₁ ω, bridgeJumpMeasure (σ₁ ω) fun j ↦ β₁ j ω)) P P₁) :
    ∫ ω, bridgeJumpCharFunReal p u (α ω) (σ ω) (fun j ↦ β j ω) ∂P =
      ∫ ω, bridgeJumpCharFunReal p u (α₁ ω) (σ₁ ω) (fun j ↦ β₁ j ω) ∂P₁ := by
  have : IsProbabilityMeasure P := hX.isBrownianBridgeReal.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure P₁ := hX₁.isBrownianBridgeReal.isGaussianProcess.isProbabilityMeasure
  let ν : Ω → Measure ℝ := fun ω ↦ bridgeJumpMeasure (σ ω) fun j ↦ β j ω
  let ν₁ : Ω₁ → Measure ℝ := fun ω ↦ bridgeJumpMeasure (σ₁ ω) fun j ↦ β₁ j ω
  let η : Ω → ℝ × ℝ × (ℕ → ℝ) := fun ω ↦ (α ω, σ ω, fun j ↦ β j ω)
  let η₁ : Ω₁ → ℝ × ℝ × (ℕ → ℝ) := fun ω ↦ (α₁ ω, σ₁ ω, fun j ↦ β₁ j ω)
  have hα : Measurable α := hX.measurable_drift
  have hσ : Measurable σ := hX.measurable_diffusion
  have hβ : ∀ j, Measurable (β j) := hX.measurable_jump
  have hηm : Measurable η :=
    hα.prodMk (hσ.prodMk (measurable_pi_iff.2 hβ))
  have hνm : Measurable ν := measurable_bridgeJumpMeasure_comp hσ hβ
  have hξm : Measurable fun ω ↦ (α ω, ν ω) := hα.prodMk hνm
  have hα₁ : Measurable α₁ := hX₁.measurable_drift
  have hσ₁ : Measurable σ₁ := hX₁.measurable_diffusion
  have hβ₁ : ∀ j, Measurable (β₁ j) := hX₁.measurable_jump
  have hη₁m : Measurable η₁ :=
    hα₁.prodMk (hσ₁.prodMk (measurable_pi_iff.2 hβ₁))
  have hν₁m : Measurable ν₁ := measurable_bridgeJumpMeasure_comp hσ₁ hβ₁
  have hξ₁m : Measurable fun ω ↦ (α₁ ω, ν₁ ω) := hα₁.prodMk hν₁m
  obtain ⟨Ω', _, P', π, η', hP'prob, hπmp, hπsurj, hη'm, hIdJoint, -⟩ :=
    Kallenberg.exists_extension_transfer (P := P₁) (P₀ := P) (S := ℝ × Measure ℝ)
      (T := ℝ × ℝ × (ℕ → ℝ)) (U := ℝ)
      (ξ := fun ω ↦ (α ω, ν ω)) (η := η) hξm hηm
      (ξ' := fun ω ↦ (α₁ ω, ν₁ ω)) (ζ := fun ω ↦ α₁ ω) hξ₁m hα₁ hId.symm
  let R1 : Set ((ℝ × Measure ℝ) × (ℝ × ℝ × (ℕ → ℝ))) :=
    {q | q.1.1 = q.2.1}
  let R2 : Set ((ℝ × Measure ℝ) × (ℝ × ℝ × (ℕ → ℝ))) :=
    {q | bridgeJumpMeasure q.2.2.1 q.2.2.2 Set.univ < ⊤}
  let R3 : ℚ → Set ((ℝ × Measure ℝ) × (ℝ × ℝ × (ℕ → ℝ))) := fun r =>
    {q | q.1.2 (Set.Iic (r : ℝ)) = bridgeJumpMeasure q.2.2.1 q.2.2.2 (Set.Iic (r : ℝ))}
  let R : Set ((ℝ × Measure ℝ) × (ℝ × ℝ × (ℕ → ℝ))) :=
    {q | q.1.1 = q.2.1 ∧ bridgeJumpMeasure q.2.2.1 q.2.2.2 Set.univ < ⊤ ∧
      ∀ r : ℚ, q.1.2 (Set.Iic (r : ℝ)) = bridgeJumpMeasure q.2.2.1 q.2.2.2 (Set.Iic (r : ℝ))}
  have hRmeas : MeasurableSet R := by
    have hνq : Measurable fun q : (ℝ × Measure ℝ) × (ℝ × ℝ × (ℕ → ℝ)) ↦
        bridgeJumpMeasure q.2.2.1 q.2.2.2 :=
      measurable_bridgeJumpMeasure.comp (measurable_snd.comp measurable_snd)
    have hR1 : MeasurableSet R1 :=
      measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
    have hR2 : MeasurableSet R2 := by
      have hmeasuniv : Measurable fun q : (ℝ × Measure ℝ) × (ℝ × ℝ × (ℕ → ℝ)) ↦
          bridgeJumpMeasure q.2.2.1 q.2.2.2 Set.univ :=
        (Measure.measurable_coe MeasurableSet.univ).comp hνq
      exact measurableSet_lt hmeasuniv measurable_const
    have hR3 : MeasurableSet (⋂ r : ℚ, R3 r) := by
      refine MeasurableSet.iInter fun r => ?_
      have hL : Measurable fun q : (ℝ × Measure ℝ) × (ℝ × ℝ × (ℕ → ℝ)) ↦
          q.1.2 (Set.Iic (r : ℝ)) :=
        (Measure.measurable_coe measurableSet_Iic).comp (measurable_snd.comp measurable_fst)
      have hR : Measurable fun q : (ℝ × Measure ℝ) × (ℝ × ℝ × (ℕ → ℝ)) ↦
          bridgeJumpMeasure q.2.2.1 q.2.2.2 (Set.Iic (r : ℝ)) :=
        (Measure.measurable_coe measurableSet_Iic).comp hνq
      exact measurableSet_eq_fun hL hR
    have hReq : R = R1 ∩ R2 ∩ ⋂ r : ℚ, R3 r := by
      ext q
      simp [R, R1, R2, R3, Set.mem_iInter, and_assoc]
    rw [hReq]
    exact (hR1.inter hR2).inter hR3
  have hR_ae_P : ∀ᵐ ω ∂P, ((fun ω ↦ (α ω, ν ω)) ω, η ω) ∈ R := by
    filter_upwards [hX.ae_summable] with ω hω
    have hfin : IsFiniteMeasure (bridgeJumpMeasure (σ ω) fun j ↦ β j ω) :=
      isFiniteMeasure_bridgeJumpMeasure (σ ω) hω
    exact ⟨rfl, hfin.measure_univ_lt_top, fun r => rfl⟩
  have hR_ae_P' : ∀ᵐ ω' ∂P',
      (((fun ω ↦ (α₁ ω, ν₁ ω)) ∘ π) ω', η' ω') ∈ R :=
    hIdJoint.symm.ae_mem_snd hRmeas (by simpa [Function.comp_def, η] using hR_ae_P)
  have hΨ_ae_P' : ∀ᵐ ω' ∂P',
      bridgeJumpCharFunReal p u (η' ω').1 (η' ω').2.1 (fun j ↦ (η' ω').2.2 j) =
        bridgeJumpCharFunReal p u (α₁ (π ω')) (σ₁ (π ω')) (fun j ↦ β₁ j (π ω')) := by
    filter_upwards [hR_ae_P'] with ω' hR
    rcases hR with ⟨h1, h2, h3⟩
    have hνeq : bridgeJumpMeasure (η' ω').2.1 (fun j ↦ (η' ω').2.2 j) =
        bridgeJumpMeasure (σ₁ (π ω')) (fun j ↦ β₁ j (π ω')) :=
      measure_eq_of_forall_Iic_rat h2 (fun r => (h3 r).symm)
    have hb' : Summable fun j ↦ (η' ω').2.2 j ^ 2 :=
      summable_sq_of_bridgeJumpMeasure_measure_univ_lt_top h2
    have hb₁ : Summable fun j ↦ β₁ j (π ω') ^ 2 := by
      apply summable_sq_of_bridgeJumpMeasure_measure_univ_lt_top
      rw [← hνeq]
      exact h2
    exact bridgeJumpCharFunReal_eq_of_bridgeJumpMeasure_eq hp1 hb' hb₁ h1.symm hνeq
  let Ψ : (ℝ × ℝ × (ℕ → ℝ)) → ℂ := fun c ↦ bridgeJumpCharFunReal p u c.1 c.2.1 c.2.2
  have hΨmeas : Measurable Ψ := measurable_bridgeJumpCharFunReal p u
  let f₁ : Ω₁ → ℂ := fun ω₁ ↦ bridgeJumpCharFunReal p u (α₁ ω₁) (σ₁ ω₁) (fun j ↦ β₁ j ω₁)
  have hf₁_meas : Measurable f₁ := hΨmeas.comp hη₁m
  have hInt1 : ∫ ω', Ψ (η' ω') ∂P' = ∫ ω, Ψ (η ω) ∂P := by
    have hcomp := (hIdJoint.comp measurable_snd).comp hΨmeas
    exact hcomp.integral_eq
  have hInt2 : ∫ ω', Ψ (η' ω') ∂P' = ∫ ω', f₁ (π ω') ∂P' := by
    refine integral_congr_ae ?_
    filter_upwards [hΨ_ae_P'] with ω' hω'
    simpa [Ψ, f₁] using hω'
  have hInt3 : ∫ ω', f₁ (π ω') ∂P' = ∫ ω₁, f₁ ω₁ ∂P₁ := by
    have hmap : P'.map π = P₁ := hπmp.map_eq
    have hπm : Measurable π := hπmp.measurable
    have hfm : AEStronglyMeasurable f₁ (Measure.map π P') := by
      rw [hmap]
      exact hf₁_meas.aestronglyMeasurable
    have h := (integral_map (μ := P') hπm.aemeasurable hfm).symm
    rwa [hmap] at h
  calc
    ∫ ω, bridgeJumpCharFunReal p u (α ω) (σ ω) (fun j ↦ β j ω) ∂P
      = ∫ ω, Ψ (η ω) ∂P := rfl
    _ = ∫ ω', Ψ (η' ω') ∂P' := hInt1.symm
    _ = ∫ ω', f₁ (π ω') ∂P' := hInt2
    _ = ∫ ω₁, f₁ ω₁ ∂P₁ := hInt3
    _ = ∫ ω₁, bridgeJumpCharFunReal p u (α₁ ω₁) (σ₁ ω₁) (fun j ↦ β₁ j ω₁) ∂P₁ := rfl

/-! ### The law of the process and the law of the coefficients -/

universe u

/-- [kallenberg2021], after Theorem 27.10: the law of a process as in formula (11) is determined by
the law of the pair `(α, ν)`, where `ν = σ² δ_0 + ∑_j β_j² δ_{β_j}`; and conversely. The two
processes may be on different spaces. -/
theorem identDistrib_iff_identDistrib_prodMk_bridgeJumpMeasure {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁}
    {X : I → Ω → ℝ} {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ} {τ : ℕ → Ω → I}
    (hX : IsBridgeJumpRepresentation X α σ β B τ P)
    {X₁ : I → Ω₁ → ℝ} {α₁ σ₁ : Ω₁ → ℝ} {β₁ : ℕ → Ω₁ → ℝ} {B₁ : I → Ω₁ → ℝ} {τ₁ : ℕ → Ω₁ → I}
    (hX₁ : IsBridgeJumpRepresentation X₁ α₁ σ₁ β₁ B₁ τ₁ P₁) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X₁ t ω) P P₁ ↔
      IdentDistrib (fun ω ↦ (α ω, bridgeJumpMeasure (σ ω) fun j ↦ β j ω))
        (fun ω ↦ (α₁ ω, bridgeJumpMeasure (σ₁ ω) fun j ↦ β₁ j ω)) P P₁ := by
  constructor
  · intro hId
    have hpcX := ae_prodMk_bridgeJumpMeasure_eq_pathCoefficients hX
    have hpcX₁ := ae_prodMk_bridgeJumpMeasure_eq_pathCoefficients hX₁
    have hcomp := hId.comp measurable_pathCoefficients
    refine ⟨?_, ?_, ?_⟩
    · exact hcomp.aemeasurable_fst.congr (Filter.EventuallyEq.symm hpcX)
    · exact hcomp.aemeasurable_snd.congr (Filter.EventuallyEq.symm hpcX₁)
    · exact (Measure.map_congr hpcX).trans (hcomp.map_eq.trans (Measure.map_congr hpcX₁).symm)
  · intro hId
    have : IsProbabilityMeasure P := hX.isBrownianBridgeReal.isGaussianProcess.isProbabilityMeasure
    have : IsProbabilityMeasure P₁ := hX₁.isBrownianBridgeReal.isGaussianProcess.isProbabilityMeasure
    obtain ⟨Z, hZm, hZ, hZX⟩ := exists_measurable_isBridgeJumpRepresentation_ae_eq hX
    obtain ⟨Z₁, hZ₁m, hZ₁, hZX₁⟩ := exists_measurable_isBridgeJumpRepresentation_ae_eq hX₁
    refine Kallenberg.Internal.RandomWalk.identDistrib_congr_ae (identDistrib_of_forall_integral_exp_sum_inner_sub_eq hZm hZ₁m
      (isExchangeableProcess_of_isBridgeJumpRepresentation hZ).zero (isExchangeableProcess_of_isBridgeJumpRepresentation hZ₁).zero
        fun K t ht h0 h1 u ↦ ?_) hZX hZX₁
    have h2 := integral_mul_exp_sum_mul_sub_of_isBridgeJumpRepresentation hZ (φ := fun _ ↦ 1) measurable_const (C := 1)
      (fun _ ↦ by simp) ht h0 h1 u
    have h3 := integral_mul_exp_sum_mul_sub_of_isBridgeJumpRepresentation hZ₁ (φ := fun _ ↦ 1) measurable_const (C := 1)
      (fun _ ↦ by simp) ht h0 h1 u
    simp only [one_mul] at h2 h3
    have h4 (x y : ℝ) : inner ℝ x y = x * y := by simp [mul_comm]
    simp only [h4]
    rw [h2, h3]
    exact integral_bridgeJumpCharFunReal_eq_of_identDistrib (sum_bridgeWeight h0 h1) hX hX₁ hId

end Kallenberg.Internal.Exchangeability
