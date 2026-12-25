/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.LConvolution
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.OuterMeasure.OfFunction
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Topology.Order.Cadlag
public import Kallenberg.Internal.Measure.Integration
public import Kallenberg.Internal.Measure.Extension
public import Kallenberg.Internal.Measure.Topology

/-! # Supplements on measures, integrals and functions of finite variation

[kallenberg2021], Chapters 1 and 2, 3.8, A1 and A2.

Results of Chapters 1 and 2 that needed a longer proof, with Lemma 3.8 and the measurable projection
and selection theorems of Appendix A1. -/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

/-- Classical decidability for the statements of this file. -/
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

universe u v

section Lemma_1_1

/-- [kallenberg2021], Theorem 1.1. The book's λ-system axioms are kept as
explicit hypotheses on a set of sets. -/
theorem Kallenberg.monotone_class_of_lambdaSystem {α : Type u}
    (C D : Set (Set α)) (hC : IsPiSystem C) (huniv : univ ∈ D)
    (hsdiff : ∀ A B, A ∈ D → B ∈ D → B ⊆ A → A \ B ∈ D)
    (hunion : ∀ A : ℕ → Set α, (∀ n, A n ∈ D) → Monotone A → (⋃ n, A n) ∈ D)
    (hCD : C ⊆ D) : ∀ A, MeasurableSet[MeasurableSpace.generateFrom C] A → A ∈ D := by
  exact _root_.Kallenberg.Internal.Measure.monotone_class_of_lambdaSystem C D hC huniv hsdiff hunion hCD

/-- [kallenberg2021], Theorem 1.1. The book's λ-system axioms determine a
Mathlib `DynkinSystem` with the same member sets. -/
theorem MeasurableSpace.exists_dynkinSystem_of_lambdaSystem {α : Type u}
    (D : Set (Set α)) (huniv : univ ∈ D)
    (hsdiff : ∀ A B, A ∈ D → B ∈ D → B ⊆ A → A \ B ∈ D)
    (hunion : ∀ A : ℕ → Set α, (∀ n, A n ∈ D) → Monotone A → (⋃ n, A n) ∈ D) :
    ∃ d : MeasurableSpace.DynkinSystem α, ∀ A, d.Has A ↔ A ∈ D := by
  exact _root_.Kallenberg.Internal.Measure.dynkinSystem_of_lambdaSystem D huniv hsdiff hunion

end Lemma_1_1

section Theorem_1_8

/-- [kallenberg2021], Theorem 1.8 (ii), with its converse. A measurable space is
standard Borel exactly when it is measurably equivalent to a Borel subset of `[0,1]`. -/
theorem Kallenberg.standardBorel_iff_measurableEquiv_subset_Icc {α : Type u}
    [MeasurableSpace α] : StandardBorelSpace α ↔
      ∃ s : Set ℝ, s ⊆ Set.Icc 0 1 ∧ MeasurableSet s ∧ Nonempty (α ≃ᵐ s) := by
  constructor
  · intro _
    exact MeasureTheory.exists_measurableEquiv_subset_Icc α
  · rintro ⟨s, -, hs, ⟨e⟩⟩
    have := hs.standardBorel
    exact e.standardBorelSpace

end Theorem_1_8

section Corollary_1_17

/-- [kallenberg2021], Corollary 1.17, increasing case. The setwise supremum of
measures increasing on measurable sets is a measure, without a finiteness assumption. -/
theorem MeasureTheory.exists_measure_eq_iSup_of_monotone {α : Type u}
    [MeasurableSpace α] (μ : ℕ → Measure α)
    (hμ : ∀ s, MeasurableSet s → Monotone fun n => μ n s) :
    ∃ ν : Measure α, ∀ s, MeasurableSet s → ν s = ⨆ n, μ n s := by
  exact Measure.exists_measure_eq_iSup_of_monotone_aux μ hμ

end Corollary_1_17

section Theorem_1_23

/-- [kallenberg2021], Theorem 1.23. Extended dominated convergence is stated
with a.e. convergence, varying real nonnegative dominators, and extended-real
integrals of those dominators. -/
theorem MeasureTheory.tendsto_integral_of_dominated_convergence_varying
    {α : Type u} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {g : α → ℝ} {fn gn : ℕ → α → ℝ}
    (hf : Measurable f) (hfn : ∀ n, Measurable (fn n))
    (hg : Measurable g) (hgn : ∀ n, Measurable (gn n))
    (hgn_nonneg : ∀ n, 0 ≤ᵐ[μ] gn n) (hg_nonneg : 0 ≤ᵐ[μ] g)
    (hbound : ∀ n, ∀ᵐ x ∂μ, |fn n x| ≤ gn n x)
    (hfn_lim : ∀ᵐ x ∂μ, Tendsto (fun n => fn n x) atTop (𝓝 (f x)))
    (hgn_lim : ∀ᵐ x ∂μ, Tendsto (fun n => gn n x) atTop (𝓝 (g x)))
    (hint : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (gn n x) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂μ)))
    (hg_int : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) < ∞) :
    Tendsto (fun n => ∫ x, fn n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  exact tendsto_integral_of_dominated_convergence_varying_aux hf hfn hg hgn hgn_nonneg hg_nonneg
    hbound hfn_lim hgn_lim hint hg_int

end Theorem_1_23

section Lemma_1_30

/-- [kallenberg2021], Lemma 1.30, associativity. Convolution of σ-finite
measures on a measurable additive group is associative. -/
theorem MeasureTheory.Measure.conv_assoc_sigmaFinite {G : Type u}
    [MeasurableSpace G] [AddGroup G] [MeasurableAdd₂ G]
    (μ ν ρ : Measure G) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    (μ.conv ν).conv ρ = μ.conv (ν.conv ρ) := by
  exact Measure.conv_assoc μ ν ρ

/-- [kallenberg2021], Lemma 1.30, commutativity. Convolution of σ-finite
measures on a measurable Abelian additive group is commutative. -/
theorem MeasureTheory.Measure.conv_comm_sigmaFinite {G : Type u}
    [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G]
    (μ ν : Measure G) [SigmaFinite μ] [SigmaFinite ν] : μ.conv ν = ν.conv μ := by
  exact Measure.conv_comm μ ν

/-- [kallenberg2021], Lemma 1.30 (i). The two set formulas for convolution
use translates of the measurable test set. -/
theorem MeasureTheory.Measure.conv_apply_eq_lintegral {G : Type u}
    [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G]
    (μ ν : Measure G) [SigmaFinite μ] [SigmaFinite ν] {B : Set G}
    (hB : MeasurableSet B) :
    μ.conv ν B = ∫⁻ s, μ ((fun x => x + s) ⁻¹' B) ∂ν ∧
      μ.conv ν B = ∫⁻ s, ν ((fun x => s + x) ⁻¹' B) ∂μ := by
  exact Measure.conv_apply_eq_lintegral_aux μ ν hB

/-- [kallenberg2021], Lemma 1.30 (ii), for an s-finite invariant measure `lam`: both displayed
section integrals are densities of `μ ∗ ν` with respect to `lam` (so they agree `lam`-a.e.; their
pointwise equality is not asserted). For the reading without s-finiteness of `lam`, see
`Kallenberg.not_convWithDensityWithoutSFinite`. -/
theorem MeasureTheory.Measure.conv_withDensity_eq_withDensity_lintegral_of_sFinite
    {G : Type u} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ ν lam : Measure G) [SigmaFinite μ] [SigmaFinite ν] [IsAddLeftInvariant lam] [SFinite lam]
    (f g : G → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hμ : μ = lam.withDensity f) (hν : ν = lam.withDensity g) :
    μ.conv ν = lam.withDensity (fun s => ∫⁻ t, f (s - t) * g t ∂lam) ∧
      μ.conv ν = lam.withDensity (fun s => ∫⁻ t, f t * g (s - t) ∂lam) := by
  exact Measure.conv_withDensity_eq_withDensity_lintegral_of_sFinite_aux μ ν lam f g hf hg hμ hν

end Lemma_1_30

section Theorem_1_31

/-- [kallenberg2021], Theorem 1.31 (iii). For `0 < p ≤ 1`, the `Lᵖ` quasinorm
satisfies the displayed sharpened triangle inequality. -/
theorem MeasureTheory.eLpNorm_add_le_rpow_sum_rpow {α : Type u}
    [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {p : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hp : 0 < p) (hp1 : p ≤ 1) :
    eLpNorm (f + g) (ENNReal.ofReal p) μ ≤
      ((eLpNorm f (ENNReal.ofReal p) μ) ^ p + (eLpNorm g (ENNReal.ofReal p) μ) ^ p) ^
        (1 / p) := by
  exact eLpNorm_add_le_rpow_sum_rpow_aux hf hg hp hp1

end Theorem_1_31

section Corollary_1_32

set_option linter.unusedVariables false in
/-- [kallenberg2021], Corollary 1.32. The integral Minkowski inequality bounds
the `Lᵖ(ν)` norm of the `μ`-integral by the `μ`-integral of the `Lᵖ(ν)` norms. -/
theorem MeasureTheory.eLpNorm_integral_le_lintegral_eLpNorm
    {S T : Type u} [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure S} {ν : Measure T} [SigmaFinite μ] [SigmaFinite ν]
    {f : S → T → ℝ} {p : ℝ} (hf : Measurable (uncurry f)) (hp : 1 ≤ p)
    (hint : ∀ᵐ t ∂ν, Integrable (fun s => f s t) μ) :
    eLpNorm (fun t => ∫ s, f s t ∂μ) (ENNReal.ofReal p) ν ≤
      ∫⁻ s, eLpNorm (f s) (ENNReal.ofReal p) ν ∂μ := by
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp
  have hpne0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hmeas : AEStronglyMeasurable (fun t => ∫ s, f s t ∂μ) ν :=
    (hf.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne0 hptop hmeas, htoReal]
  have hs : ∀ s, eLpNorm (f s) (ENNReal.ofReal p) ν =
      (∫⁻ t, ‖f s t‖ₑ ^ p ∂ν) ^ (1 / p) := fun s => by
    have hfs : Measurable (f s) := hf.comp measurable_prodMk_left
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne0 hptop hfs.aestronglyMeasurable, htoReal]
  rw [lintegral_congr hs]
  calc (∫⁻ t, ‖∫ s, f s t ∂μ‖ₑ ^ p ∂ν) ^ (1 / p)
      ≤ (∫⁻ t, (∫⁻ s, ‖f s t‖ₑ ∂μ) ^ p ∂ν) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun t =>
          ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) hp0.le)
          (one_div_pos.2 hp0).le
    _ ≤ ∫⁻ s, (∫⁻ t, ‖f s t‖ₑ ^ p ∂ν) ^ (1 / p) ∂μ :=
        MeasureTheory.lintegral_rpow_lintegral_le
          (g := fun s t => ‖f s t‖ₑ) hf.enorm hp

end Corollary_1_32

section Lemma_1_33

/-- [kallenberg2021], Lemma 1.33, case `0 < p < 1`. Every function-level Cauchy
sequence for the `Lᵖ` quasinorm has an `Lᵖ` limit in the same quasinorm. -/
theorem MeasureTheory.exists_memLp_tendsto_of_cauchy_eLpNorm {α : Type u}
    [MeasurableSpace α] {μ : Measure α} {fn : ℕ → α → ℝ} {p : ℝ≥0∞}
    (hp : 0 < p) (hp1 : p < 1) (hfn : ∀ n, MemLp (fn n) p μ)
    (hcauchy : Tendsto (fun mn : ℕ × ℕ => eLpNorm (fn mn.1 - fn mn.2) p μ)
      atTop (𝓝 0)) :
    ∃ f : α → ℝ, MemLp f p μ ∧ Tendsto (fun n => eLpNorm (fn n - f) p μ) atTop (𝓝 0) := by
  exact exists_memLp_tendsto_of_cauchy_eLpNorm_aux hp hp1 hfn hcauchy

end Lemma_1_33

section Lemma_1_34

/-- [kallenberg2021], Lemma 1.34. Under a.e. convergence in `Lᵖ`, quasinorm
convergence of the differences is equivalent to convergence of the norms. -/
theorem MeasureTheory.tendsto_eLpNorm_sub_iff_tendsto_eLpNorm {α : Type u}
    [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {fn : ℕ → α → ℝ} {p : ℝ≥0∞}
    (hp : 0 < p) (hp_top : p ≠ ∞) (hf : MemLp f p μ) (hfn : ∀ n, MemLp (fn n) p μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => fn n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => eLpNorm (fn n - f) p μ) atTop (𝓝 0) ↔
      Tendsto (fun n => eLpNorm (fn n) p μ) atTop (𝓝 (eLpNorm f p μ)) := by
  exact tendsto_eLpNorm_sub_iff_tendsto_eLpNorm_aux hp hp_top hf hfn hlim

end Lemma_1_34

section Lemma_1_39

/-- [kallenberg2021], Lemma 1.39. Lusin approximation is expressed using the
measure of the exact disagreement sets, not merely convergence in measure. -/
theorem Kallenberg.exists_continuous_tendsto_measure_ne {α : Type u}
    [MetricSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) :
    ∃ g : ℕ → C(α, ℝ), Tendsto (fun n => μ {x | g n x ≠ f x}) atTop (𝓝 0) := by
  choose g hg using fun n : ℕ =>
    Kallenberg.Internal.Measure.exists_continuousMap_measure_ne_lt μ hf
      (ε := (n : ℝ≥0∞)⁻¹) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  exact ⟨g, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) (fun n => (hg n).le)⟩

end Lemma_1_39

section Lemma_2_3

/-- [kallenberg2021], Lemma 2.3. The outer measure obtained from countable
covers by bounded open real intervals is `volume.toOuterMeasure`. -/
theorem Kallenberg.outerMeasure_openIntervalCovers_eq_volume :
    let m : Set ℝ → ℝ≥0∞ := fun I =>
      if ∃ a b : ℝ, I = Set.Ioo a b then volume I else ∞
    have hm : m ∅ = 0 := by
      have h : ∃ a b : ℝ, (∅ : Set ℝ) = Set.Ioo a b := ⟨0, 0, by simp⟩
      simp [m, h]
    OuterMeasure.ofFunction m hm = volume.toOuterMeasure := by
  let m : Set ℝ → ℝ≥0∞ := fun I =>
    if ∃ a b : ℝ, I = Set.Ioo a b then volume I else ∞
  have hm : m ∅ = 0 := by
    have h : ∃ a b : ℝ, (∅ : Set ℝ) = Set.Ioo a b := ⟨0, 0, by simp⟩
    simp [m, h]
  change OuterMeasure.ofFunction m hm = volume.toOuterMeasure
  let ν : OuterMeasure ℝ := OuterMeasure.ofFunction m hm
  change ν = volume.toOuterMeasure
  have hmI (a b : ℝ) : m (Ioo a b) = volume (Ioo a b) := by
    simp [m, show ∃ c d : ℝ, Ioo a b = Ioo c d from ⟨a, b, rfl⟩]
  have hIoo (a b : ℝ) : ν (Ioo a b) = volume (Ioo a b) := by
    apply le_antisymm
    · exact (OuterMeasure.ofFunction_le _).trans_eq (hmI a b)
    · rw [isOpen_Ioo.measure_eq_iSup_isCompact volume]
      refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp
      let c := (a + sInf K) / 2
      let d := (sSup K + b) / 2
      have haK : a < sInf K := (hKU (hK.isClosed.csInf_mem hKne hK.isBounded.bddBelow)).1
      have hKb : sSup K < b := (hKU (hK.isClosed.csSup_mem hKne hK.isBounded.bddAbove)).2
      have hac : a < c := by dsimp [c]; linarith
      have hdb : d < b := by dsimp [d]; linarith
      have hKcd : K ⊆ Icc c d := by
        intro x hx
        have hx' := hK.isBounded.subset_Icc_sInf_sSup hx
        dsimp [c, d]
        constructor <;> linarith [hx'.1, hx'.2]
      have hcdI : Icc c d ⊆ Ioo a b := fun x hx =>
        ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
      have hcomp : ENNReal.ofReal (d - c) ≤ ν (Ioo a b) := by
        change ENNReal.ofReal (d - c) ≤ OuterMeasure.ofFunction m hm (Ioo a b)
        rw [OuterMeasure.ofFunction_eq_iInf_mem (P := fun s => ∃ a b : ℝ, s = Ioo a b)
          m hm (fun s hs => by simp [m, hs])]
        refine le_iInf fun f => le_iInf fun hf => le_iInf fun hcover => ?_
        choose u v huv using hf
        have hcover' : Icc c d ⊆ ⋃ i, Iotop (u i) (v i) := by
          intro x hx
          have hx' := hcover (hcdI hx)
          simp only [mem_iUnion] at hx' ⊢
          obtain ⟨i, hi⟩ := hx'
          refine ⟨i, ?_⟩
          rw [huv i] at hi
          exact Ioo_subset_Iotop hi
        have hl := StieltjesFunction.id.length_subadditive_Icc_Ioo hcover'
        simpa only [StieltjesFunction.id_apply, id_eq, huv, hmI, Real.volume_Ioo] using hl
      exact (measure_mono hKcd).trans (Real.volume_Icc.trans_le hcomp)
  have hsingle (a : ℝ) : ν {a} = 0 := by
    apply le_antisymm ?_ (by simp)
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    let r : ℝ := (ε : ℝ) / 2
    have hr : 0 < r := by dsimp [r]; positivity
    let f : ℕ → Set ℝ := fun n => if n = 0 then Ioo (a - r) (a + r) else ∅
    have hcover : {a} ⊆ ⋃ i, f i := by
      intro x hx
      rw [mem_singleton_iff] at hx
      subst x
      apply mem_iUnion_of_mem 0
      simp only [f, ite_eq_left rfl, mem_Ioo]
      constructor <;> linarith [hr]
    change OuterMeasure.ofFunction m hm {a} ≤ 0 + ε
    rw [OuterMeasure.ofFunction_apply]
    apply le_trans (iInf_le_of_le f (iInf_le _ hcover)) ?_
    calc
      ∑' i, m (f i) = m (f 0) := tsum_eq_single 0 (by
        intro n hn
        simp [f, hn, hm])
      _ = volume (Ioo (a - r) (a + r)) := by simp [f, hmI]
      _ = ENNReal.ofReal ((ε : ℝ)) := by
        rw [Real.volume_Ioo]
        congr 1
        dsimp [r]
        ring
      _ ≤ 0 + ε := by simp
  have hIoc (a b : ℝ) (hab : a < b) : ν (Ioc a b) = volume (Ioc a b) := by
    have hset : Ioc a b = Ioo a b ∪ {b} := by
      ext x
      simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · rintro ⟨hax, hxb⟩
        by_cases hxb' : x = b
        · exact Or.inr hxb'
        · exact Or.inl ⟨hax, lt_of_le_of_ne hxb hxb'⟩
      · rintro (⟨hax, hxb⟩ | rfl)
        · exact ⟨hax, hxb.le⟩
        · exact ⟨hab, le_rfl⟩
    conv_lhs => rw [hset]
    apply le_antisymm
    · calc
        ν (Ioo a b ∪ {b}) ≤ ν (Ioo a b) + ν {b} := measure_union_le _ _
        _ = volume (Ioo a b) + 0 := by rw [hIoo, hsingle]
        _ = volume (Ioc a b) := by rw [Real.volume_Ioo, Real.volume_Ioc, add_zero]
    · calc
        volume (Ioc a b) = volume (Ioo a b) := by rw [Real.volume_Ioo, Real.volume_Ioc]
        _ = ν (Ioo a b) := (hIoo a b).symm
        _ ≤ ν (Ioo a b ∪ {b}) := ν.mono subset_union_left
  have hIoc' (a b : ℝ) : ν (Ioc a b) = volume (Ioc a b) := by
    by_cases hab : a < b
    · exact hIoc a b hab
    · rw [Ioc_eq_empty_of_le (le_of_not_gt hab), measure_empty, measure_empty]
  have hIic (a : ℝ) : MeasurableSet[ν.caratheodory] (Iic a) := by
    apply (OuterMeasure.isCaratheodory_iff_le' ν).mpr
    intro t
    conv_rhs => rw [OuterMeasure.ofFunction_apply]
    refine le_iInf fun f => le_iInf fun hf => ?_
    have hL : ν (t ∩ Iic a) ≤ ∑' i, ν (f i ∩ Iic a) := by
      calc
        ν (t ∩ Iic a) ≤ ν (⋃ i, f i ∩ Iic a) := by
          apply ν.mono
          rw [← iUnion_inter]
          exact inter_subset_inter_left _ hf
        _ ≤ ∑' i, ν (f i ∩ Iic a) := measure_iUnion_le _
    have hR : ν (t \ Iic a) ≤ ∑' i, ν (f i \ Iic a) := by
      calc
        ν (t \ Iic a) ≤ ν (⋃ i, f i \ Iic a) := by
          apply ν.mono
          rw [← iUnion_sdiff]
          exact sdiff_subset_sdiff_left hf
        _ ≤ ∑' i, ν (f i \ Iic a) := measure_iUnion_le _
    calc
      ν (t ∩ Iic a) + ν (t \ Iic a) ≤
          (∑' i, ν (f i ∩ Iic a)) + ∑' i, ν (f i \ Iic a) := add_le_add hL hR
      _ = ∑' i, (ν (f i ∩ Iic a) + ν (f i \ Iic a)) := by rw [ENNReal.tsum_add]
      _ ≤ ∑' i, m (f i) := by
        apply ENNReal.tsum_le_tsum
        intro i
        by_cases ht : ∃ c d : ℝ, f i = Ioo c d
        · obtain ⟨c, d, hi⟩ := ht
          rw [hi]
          by_cases had : d ≤ a
          · have hleft : Ioo c d ∩ Iic a = Ioo c d :=
              inter_eq_self_of_subset_left fun x hx => hx.2.le.trans had
            have hright : Ioo c d \ Iic a = ∅ := by
              rw [show Ioo c d \ Iic a = Ioo (max c a) d by
                ext x
                simp only [Set.mem_sdiff, mem_Ioo, mem_Iic, not_le]
                constructor
                · rintro ⟨⟨hcx, hxd⟩, hax⟩
                  exact ⟨max_lt hcx hax, hxd⟩
                · rintro ⟨hmax, hxd⟩
                  exact ⟨⟨(le_max_left _ _).trans_lt hmax, hxd⟩, (le_max_right _ _).trans_lt hmax⟩]
              exact Ioo_eq_empty_of_le (had.trans (le_max_right _ _))
            rw [hleft, hright, hmI, hIoo]
            simp
          · have ha : a < d := lt_of_not_ge had
            have hleft : Ioo c d ∩ Iic a = Ioc c a := by
              ext x
              simp only [mem_inter_iff, mem_Ioo, mem_Ioc, mem_Iic]
              constructor
              · rintro ⟨⟨hcx, _⟩, hxa⟩
                exact ⟨hcx, hxa⟩
              · rintro ⟨hcx, hxa⟩
                exact ⟨⟨hcx, hxa.trans_lt ha⟩, hxa⟩
            have hright : Ioo c d \ Iic a = Ioo (max c a) d := by
              ext x
              simp only [Set.mem_sdiff, mem_Ioo, mem_Iic, not_le]
              constructor
              · rintro ⟨⟨hcx, hxd⟩, hax⟩
                exact ⟨max_lt hcx hax, hxd⟩
              · rintro ⟨hmax, hxd⟩
                exact ⟨⟨(le_max_left _ _).trans_lt hmax, hxd⟩, (le_max_right _ _).trans_lt hmax⟩
            rw [hleft, hright, hIoc', hIoo, hmI, Real.volume_Ioc, Real.volume_Ioo,
              Real.volume_Ioo]
            by_cases hac : a ≤ c
            · rw [max_eq_left hac]
              have hz : a - c ≤ 0 := sub_nonpos.mpr hac
              rw [ENNReal.ofReal_eq_zero.mpr hz, zero_add]
            · rw [max_eq_right (le_of_not_ge hac)]
              rw [← ENNReal.ofReal_add (sub_nonneg.mpr (le_of_not_ge hac))
                (sub_nonneg.mpr ha.le)]
              ring_nf
              rfl
        · have htop : m (f i) = ∞ := by simp [m, ht]
          rw [htop]
          exact le_top
  have hBorel : borel ℝ ≤ ν.caratheodory := by
    rw [borel_eq_generateFrom_Iic]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨a, rfl⟩
    exact hIic a
  have htrim : ν.trim = ν := by
    refine le_antisymm (fun A => ?_) (OuterMeasure.le_trim _)
    rw [OuterMeasure.trim_eq_iInf]
    change (⨅ (t) (_ : A ⊆ t) (_ : MeasurableSet t), ν t) ≤ OuterMeasure.ofFunction m hm A
    rw [OuterMeasure.ofFunction_eq_iInf_mem (P := fun s => ∃ a b : ℝ, s = Ioo a b)
          m hm (fun s hs => by simp [m, hs])]
    refine le_iInf fun f => le_iInf fun hf => le_iInf fun hcover => ?_
    apply iInf_le_of_le (⋃ i, f i)
    apply iInf_le_of_le hcover
    apply iInf_le_of_le (MeasurableSet.iUnion fun i => ?_)
    · calc
        ν (⋃ i, f i) ≤ ∑' i, ν (f i) := measure_iUnion_le _
        _ ≤ ∑' i, m (f i) := ENNReal.tsum_le_tsum fun i => OuterMeasure.ofFunction_le _
    · obtain ⟨a, b, h⟩ := hf i
      rw [h]
      exact measurableSet_Ioo
  let μν : Measure ℝ := ν.toMeasure hBorel
  let : IsLocallyFiniteMeasure μν := ⟨fun x =>
    ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
      rw [show μν (Ioo (x - 1) (x + 1)) = ν (Ioo (x - 1) (x + 1)) from
        toMeasure_apply ν hBorel measurableSet_Ioo, hIoo]
      exact measure_Ioo_lt_top⟩⟩
  have hμν : μν = volume := by
    apply Measure.ext_of_Ioc μν volume fun a b hab => ?_
    calc
      μν (Ioc a b) = ν (Ioc a b) := toMeasure_apply ν hBorel measurableSet_Ioc
      _ = volume (Ioc a b) := hIoc a b hab
  calc
    ν = ν.trim := htrim.symm
    _ = μν.toOuterMeasure := (toMeasure_toOuterMeasure ν hBorel).symm
    _ = volume.toOuterMeasure := congrArg (fun μ : Measure ℝ => μ.toOuterMeasure) hμν

end Lemma_2_3

section Lemma_2_4

/-- [kallenberg2021], Lemma 2.4. Every left-infinite closed interval is
Carathéodory measurable for the outer Lebesgue measure identified in Lemma 2.3. -/
theorem Kallenberg.measurableSet_caratheodory_volume_Iic (a : ℝ) :
    MeasurableSet[volume.toOuterMeasure.caratheodory] (Set.Iic a) := by
  exact le_toOuterMeasure_caratheodory volume _ measurableSet_Iic

end Lemma_2_4

section Theorem_2_14

/-- [kallenberg2021], Theorem 2.14. Locally finite measures on `ℝ` are in
bijection with right-continuous nondecreasing functions normalized at zero,
with the prescribed values on half-open intervals. -/
theorem Kallenberg.exists_equiv_isFiniteMeasureOnCompacts_normalizedStieltjes :
    ∃ e : {μ : Measure ℝ // IsFiniteMeasureOnCompacts μ} ≃
      {F : StieltjesFunction ℝ // F 0 = 0},
      ∀ (μ : {μ : Measure ℝ // IsFiniteMeasureOnCompacts μ}) (a b : ℝ), a < b →
        μ.1 (Set.Ioc a b) = ENNReal.ofReal ((e μ).1 b - (e μ).1 a) := by
  let e : {μ : Measure ℝ // IsFiniteMeasureOnCompacts μ} ≃
      {F : StieltjesFunction ℝ // F 0 = 0} := {
    toFun μ := by
      letI := μ.2
      exact ⟨Measure.normalizedStieltjes μ.1, Measure.normalizedStieltjes_zero μ.1⟩
    invFun F := ⟨F.1.measure, inferInstance⟩
    left_inv μ := by
      let := μ.2
      exact Subtype.ext (Measure.measure_normalizedStieltjes μ.1)
    right_inv F := Subtype.ext <|
      (Measure.normalizedStieltjes F.1.measure).eq_of_measure_of_eq F.1 (y := 0)
        (Measure.measure_normalizedStieltjes F.1.measure) (by simpa using F.2.symm) }
  refine ⟨e, fun μ a b hab => ?_⟩
  let := μ.2
  change μ.1 (Ioc a b) = ENNReal.ofReal
    (Measure.normalizedStieltjes μ.1 b - Measure.normalizedStieltjes μ.1 a)
  exact (congrArg (fun ν : Measure ℝ => ν (Ioc a b))
    (Measure.measure_normalizedStieltjes μ.1)).symm.trans
      ((Measure.normalizedStieltjes μ.1).measure_Ioc a b)

end Theorem_2_14

section Theorem_2_15

/-- [kallenberg2021], Theorem 2.15. A right-continuous nondecreasing function
is a.e. differentiable. -/
theorem Kallenberg.stieltjes_ae_differentiableAt (F : StieltjesFunction ℝ) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ F x := by
  filter_upwards [F.ae_hasDerivAt] with x hx
  exact hx.differentiableAt

/-- [kallenberg2021], Theorem 2.15. For the absolutely continuous integral
function and a normalized singular Stieltjes component, the function
decomposition is equivalent to identification of the derivative a.e. -/
theorem Kallenberg.stieltjes_decomposition_iff_deriv_eq
    (F : StieltjesFunction ℝ) (hF0 : F 0 = 0) (f : ℝ → ℝ≥0)
    (hf : LocallyIntegrable (fun x => (f x : ℝ)) volume) :
    let Fa : ℝ → ℝ := fun x => if 0 ≤ x then ∫ t in Set.Ioc 0 x, (f t : ℝ)
      else -(∫ t in Set.Ioc x 0, (f t : ℝ))
    (∃ Fs : StieltjesFunction ℝ, Fs 0 = 0 ∧ Fs.measure ⟂ₘ volume ∧ ∀ x, F x = Fa x + Fs x) ↔
      ∀ᵐ x ∂volume, deriv F x = (f x : ℝ) := by
  dsimp only
  let Fa : StieltjesFunction ℝ := Measure.integralStieltjes f hf
  constructor
  · rintro ⟨Fs, hFs0, hFs, hdecomp⟩
    have hFeq : F = Fa + Fs := by
      apply StieltjesFunction.ext
      intro x
      simpa only [Fa, StieltjesFunction.add_apply, Measure.integralStieltjes_apply] using hdecomp x
    rw [hFeq]
    filter_upwards [Measure.ae_hasDerivAt_integralStieltjes f hf,
      Fs.ae_hasDerivAt_zero_of_mutuallySingular hFs] with x ha hs
    change deriv (fun y => (Measure.integralStieltjes f hf) y + Fs y) x = (f x : ℝ)
    have hh : HasDerivAt (fun y => (Measure.integralStieltjes f hf) y + Fs y)
        ((f x : ℝ) + 0) x := ha.add hs
    exact hh.deriv.trans (add_zero _)
  · intro hder
    let μs : Measure ℝ := F.measure.singularPart volume
    let : IsFiniteMeasureOnCompacts μs := inferInstance
    let Fs : StieltjesFunction ℝ := Measure.normalizedStieltjes μs
    have hrn : F.measure.rnDeriv volume =ᵐ[volume] fun x => (f x : ℝ≥0∞) := by
      filter_upwards [F.ae_hasDerivAt, hder, Measure.rnDeriv_lt_top F.measure volume] with x hx hxf htop
      have hxt : (F.measure.rnDeriv volume x).toReal = (f x : ℝ) := by
        rw [← hxf]
        exact hx.deriv.symm
      exact (ENNReal.toReal_eq_toReal_iff' (x := F.measure.rnDeriv volume x)
        (y := (f x : ℝ≥0∞)) htop.ne ENNReal.coe_ne_top).mp (by simpa using hxt)
    have hm : F.measure = (Fs + Fa).measure := by
      symm
      calc
        (Fs + Fa).measure = μs + volume.withDensity (fun x => (f x : ℝ≥0∞)) := by
          simp only [StieltjesFunction.measure_add, Fs, Fa,
            Measure.measure_normalizedStieltjes, Measure.measure_integralStieltjes]
        _ = μs + volume.withDensity (F.measure.rnDeriv volume) := by
          rw [withDensity_congr_ae hrn]
        _ = F.measure := by
          change F.measure.singularPart volume + volume.withDensity (F.measure.rnDeriv volume) = F.measure
          rw [add_comm]
          exact Measure.rnDeriv_add_singularPart F.measure volume
    have hFeq : F = Fs + Fa := F.eq_of_measure_of_eq (Fs + Fa) hm (by
      change F 0 = Fs 0 + Fa 0
      calc
        F 0 = 0 := hF0
        _ = Fs 0 + Fa 0 := by simp [Fs, Fa])
    refine ⟨Fs, by simp [Fs], ?_, fun x => ?_⟩
    · change (Measure.normalizedStieltjes μs).measure ⟂ₘ volume
      rw [Measure.measure_normalizedStieltjes]
      exact Measure.mutuallySingular_singularPart F.measure volume
    · simpa only [Fs, Fa, StieltjesFunction.add_apply, Measure.integralStieltjes_apply, add_comm]
        using congrArg (fun G : StieltjesFunction ℝ => G x) hFeq

end Theorem_2_15

section Lemma_2_17

/-- [kallenberg2021], Lemma 2.17. The oriented distribution function of a
locally finite measure has derivative zero almost everywhere on every Borel
null set for that measure. -/
theorem Kallenberg.deriv_distribution_eq_zero_on_null
    (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] {A : Set ℝ}
    (hA : MeasurableSet A) (hμA : μ A = 0) :
    let F : ℝ → ℝ := fun x => if 0 ≤ x then (μ (Set.Ioc 0 x)).toReal
      else -(μ (Set.Ioc x 0)).toReal
    ∀ᵐ x ∂(volume.restrict A), deriv F x = 0 := by
  change ∀ᵐ x ∂(volume.restrict A), deriv (Measure.normalizedStieltjes μ) x = 0
  have hd : ∀ᵐ x ∂volume, HasDerivAt (Measure.normalizedStieltjes μ)
      ((μ.rnDeriv volume x).toReal) x := by
    simpa only [Measure.measure_normalizedStieltjes] using
      (Measure.normalizedStieltjes μ).ae_hasDerivAt
  have hr := Measure.rnDeriv_restrict μ volume hA
  rw [Measure.restrict_eq_zero.mpr hμA] at hr
  filter_upwards [ae_restrict_of_ae hd, ae_restrict_of_ae hr,
    ae_restrict_of_ae (Measure.rnDeriv_zero volume), ae_restrict_mem hA] with x hx hr hz hxA
  have hi : A.indicator (μ.rnDeriv volume) x = 0 := hr.symm.trans hz
  rw [indicator_of_mem hxA] at hi
  rw [hx.deriv, hi, ENNReal.toReal_zero]

end Lemma_2_17

section Theorem_2_21

/-- [kallenberg2021], Theorem 2.21 (i). A locally finite-variation function is a
difference of nondecreasing functions whose increments dominate total variation. -/
theorem Kallenberg.exists_monotone_sub_monotone_variation_le {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) :
    ∃ Fp Fm : ℝ → ℝ, Monotone Fp ∧ Monotone Fm ∧ F = Fp - Fm ∧
      ∀ s t : ℝ, s < t → eVariationOn F (Set.Icc s t) ≤
        ENNReal.ofReal ((Fp t - Fp s) + (Fm t - Fm s)) := by
  obtain ⟨Fp, Fm, hFp, hFm, hF_eq, hvar⟩ :=
    hF.exists_monotoneOn_sub_monotoneOn'
  rw [monotoneOn_univ] at hFp hFm
  refine ⟨Fp, Fm, hFp, hFm, hF_eq, fun s t hst => ?_⟩
  rw [hvar s (mem_univ s) t (mem_univ t),
    variationOnFromTo.eq_of_le _ _ hst.le]
  have hfin : eVariationOn F (Icc s t) ≠ ∞ := by
    have hfin0 := hF s t (mem_univ s) (mem_univ t)
    change eVariationOn F (univ ∩ Icc s t) ≠ ∞ at hfin0
    simpa only [univ_inter] using hfin0
  simpa only [univ_inter] using (ENNReal.ofReal_toReal hfin).ge

end Theorem_2_21

section Theorem_2_22

/-- [kallenberg2021], Theorem 2.22 (i): a function of locally finite variation on `ℝ` is the
sum of a càdlàg and a càglàd function (the printed existential form). -/
theorem Kallenberg.exists_cadlag_add_caglad_of_locallyBoundedVariation {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) :
    ∃ Fr Fl : ℝ → ℝ, F = Fr + Fl ∧ IsCadlag Fr ∧ IsCaglad Fl := by
  exact Kallenberg.Internal.Measure.exists_cadlag_add_caglad_of_locallyBoundedVariation hF

/-- Auxiliary to [kallenberg2021], Theorem 2.22 (i): the explicit left-continuous part, with the
jump sums over `[t, 0)` for `t ≤ 0`. -/
theorem Kallenberg.isCadlag_sub_and_isCaglad_jumpPart {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) :
    let Fl : ℝ → ℝ := fun t => if 0 < t then
        ∑' s : Set.Ico 0 t, (rightLim F s - F s)
      else -(∑' s : Set.Ico t 0, (rightLim F s - F s))
    IsCadlag (F - Fl) ∧ IsCaglad Fl := by
  change IsCadlag (F - Kallenberg.Internal.Measure.jumpPart F) ∧
    IsCaglad (Kallenberg.Internal.Measure.jumpPart F)
  exact Kallenberg.Internal.Measure.isCadlag_sub_jumpPart_and_isCaglad_jumpPart hF

/-- [kallenberg2021], Theorem 2.22 (ii). Right-continuity of `F` gives
right-continuity of both minimal Jordan components based at zero. -/
theorem Kallenberg.isRightContinuous_minimalJordanComponents {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) (hFc : IsRightContinuous F) :
    IsRightContinuous (fun x =>
      (variationOnFromTo F univ 0 x + F x - F 0) / 2) ∧
    IsRightContinuous (fun x =>
      (variationOnFromTo F univ 0 x - F x + F 0) / 2) := by
  have hv (x : ℝ) : ContinuousWithinAt (variationOnFromTo F univ 0) (Ioi x) x := by
    have hx := variationOnFromTo.tendsto_right (s := (univ : Set ℝ)) (a := 0) (b := x) (l := F x)
      (mem_univ 0) (mem_univ x) hF (by
      simpa only [ContinuousWithinAt, univ_inter] using hFc x)
    change Tendsto (variationOnFromTo F univ 0) (𝓝[>] x)
      (𝓝 (variationOnFromTo F univ 0 x))
    simpa only [dist_self, add_zero, univ_inter] using hx
  constructor
  · intro x
    exact (((hv x).add (hFc x)).sub_const (F 0)).div_const 2
  · intro x
    exact (((hv x).sub (hFc x)).add_const (F 0)).div_const 2

end Theorem_2_22

section Theorem_3_8

/-- [kallenberg2021], Theorem 3.8 (iii). On a compact lcscH group, every Haar
measure is right invariant as well as left invariant. -/
theorem MeasureTheory.Measure.isMulRightInvariant_of_compactSpace
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [CompactSpace G]
    (μ : Measure G) [IsHaarMeasure μ] : μ.IsMulRightInvariant := by
  exact MeasureTheory.Measure.isMulRightInvariant_of_compactSpace_of_isHaarMeasure μ

end Theorem_3_8

section Theorem_A1_2

/-- [kallenberg2021], Theorem A1.2 (i). The projection of a product-measurable
set with standard Borel second factor belongs to every probability completion. -/
theorem Kallenberg.nullMeasurableSet_fst_image {Ω S : Type u}
    [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S]
    {A : Set (Ω × S)} (hA : MeasurableSet A) (P : Measure Ω) [IsProbabilityMeasure P] :
    NullMeasurableSet (Prod.fst '' A) P := by
  exact MeasureTheory.nullMeasurableSet_fst_image_of_standardBorelSpace hA P

/-- [kallenberg2021], Theorem A1.2 (ii), nonempty-target case. For every
probability measure there is a measurable selection a.e. on the projection. -/
theorem Kallenberg.exists_measurable_selection_ae {Ω S : Type u}
    [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {A : Set (Ω × S)} (hA : MeasurableSet A) (P : Measure Ω) [IsProbabilityMeasure P] :
    ∃ ξ : Ω → S, Measurable ξ ∧
      ∀ᵐ ω ∂P, ω ∈ Prod.fst '' A → (ω, ξ ω) ∈ A := by
  exact MeasureTheory.exists_measurable_selection_ae_of_standardBorelSpace hA P

end Theorem_A1_2

section Filter_to_net

/-- [kallenberg2021], Lemmas A2.1–A2.2. Every nontrivial filter is the image of
`atTop` under a net on a nonempty directed preorder. -/
theorem Kallenberg.exists_net_map_atTop_eq {X : Type u} (F : Filter X) [NeBot F] :
    ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (net : ι → X), map net atTop = F := by
  exact Kallenberg.Internal.Measure.exists_net_map_atTop_eq F

end Filter_to_net

section Lemma_A2_1

/-- [kallenberg2021], Lemma A2.1 (i)–(ii). Closedness is equivalent to
containing the limit of every convergent net in the set. -/
theorem Kallenberg.isClosed_iff_tendsto_net_mem {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsClosed A ↔ ∀ {ι : Type u} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
      (net : ι → X) (x : X), (∀ i, net i ∈ A) → Tendsto net atTop (𝓝 x) → x ∈ A := by
  constructor
  · intro hA ι _ _ _ net x hmem hx
    exact hA.mem_of_tendsto hx (Eventually.of_forall hmem)
  · intro h
    rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨ι, _, _, _, net, hmem, ht⟩ :=
      Kallenberg.Internal.Measure.exists_net_tendsto_of_mem_closure hx
    exact h net x hmem ht

/-- [kallenberg2021], Lemma A2.1 (i)–(iii). Closedness is equivalent to
containing every cluster point of every net in the set. -/
theorem Kallenberg.isClosed_iff_clusterPt_net_mem {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsClosed A ↔ ∀ {ι : Type u} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
      (net : ι → X) (x : X), (∀ i, net i ∈ A) → MapClusterPt x atTop net → x ∈ A := by
  constructor
  · intro hA ι _ _ _ net x hmem hx
    exact hA.mem_of_mapClusterPt hx (Eventually.of_forall hmem)
  · intro h
    rw [Kallenberg.isClosed_iff_tendsto_net_mem]
    intro ι _ _ _ net x hmem hx
    exact h net x hmem hx.mapClusterPt

/-- [kallenberg2021], Lemma A2.1, metric-sequence case. In a metric space it
suffices to test limits and cluster points of sequences. -/
theorem Kallenberg.isClosed_iff_sequence_mem_of_metric {X : Type u} [MetricSpace X] {A : Set X} :
    (IsClosed A ↔
      ∀ (seq : ℕ → X) (x : X), (∀ n, seq n ∈ A) → Tendsto seq atTop (𝓝 x) → x ∈ A) ∧
    (IsClosed A ↔
      ∀ (seq : ℕ → X) (x : X), (∀ n, seq n ∈ A) → MapClusterPt x atTop seq → x ∈ A) := by
  refine ⟨⟨fun hA seq x hmem hx => hA.mem_of_tendsto hx (Eventually.of_forall hmem), ?_⟩,
    ⟨fun hA seq x hmem hx => hA.mem_of_mapClusterPt hx (Eventually.of_forall hmem), ?_⟩⟩
  · intro h
    apply isSeqClosed_iff_isClosed.1
    intro seq x hmem hx
    exact h seq x hmem hx
  · intro h
    apply isSeqClosed_iff_isClosed.1
    intro seq x hmem hx
    exact h seq x hmem hx.mapClusterPt

end Lemma_A2_1

section Lemma_A2_2

/-- [kallenberg2021], Lemma A2.2 (i)–(ii). Compactness is equivalent to every
net in the set having a cluster point in the set. -/
theorem Kallenberg.isCompact_iff_exists_clusterPt_net {X : Type u} [TopologicalSpace X]
    {A : Set X} : IsCompact A ↔ ∀ {ι : Type u} [Preorder ι] [IsDirected ι (· ≤ ·)]
      [Nonempty ι] (net : ι → X), (∀ i, net i ∈ A) →
        ∃ x ∈ A, MapClusterPt x atTop net := by
  constructor
  · intro hA ι _ _ _ net hmem
    exact hA (f := map net atTop) (le_principal_iff.2 (mem_map.2 (univ_mem' hmem)))
  · intro h
    exact Kallenberg.Internal.Measure.isCompact_of_forall_net h

set_option linter.unusedVariables false in
/-- [kallenberg2021], Lemma A2.2, unique-cluster-point assertion. A net in a
compact set with exactly one cluster point converges to that point. -/
theorem Kallenberg.tendsto_of_unique_clusterPt_of_isCompact {X : Type u} [TopologicalSpace X]
    {A : Set X} (hA : IsCompact A) {ι : Type u} [Preorder ι] [IsDirected ι (· ≤ ·)]
    [Nonempty ι] (net : ι → X) (hnet : ∀ i, net i ∈ A) (x : X)
    (hx : MapClusterPt x atTop net) (hunique : ∀ y, MapClusterPt y atTop net → y = x) :
    Tendsto net atTop (𝓝 x) := by
  exact hA.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hnet)
    fun y _ hy => hunique y hy

/-- [kallenberg2021], Lemma A2.2, metric-sequence case. In a metric space it
suffices to test existence of cluster points for sequences. -/
theorem Kallenberg.isCompact_iff_exists_clusterPt_sequence_of_metric
    {X : Type u} [MetricSpace X] {A : Set X} : IsCompact A ↔
      ∀ seq : ℕ → X, (∀ n, seq n ∈ A) → ∃ x ∈ A, MapClusterPt x atTop seq := by
  constructor
  · intro hA seq hmem
    exact hA (f := map seq atTop) (le_principal_iff.2 (mem_map.2 (univ_mem' hmem)))
  · intro h
    refine IsSeqCompact.isCompact ?_
    intro seq hmem
    obtain ⟨x, hxA, hx⟩ := h seq hmem
    obtain ⟨ψ, hψ, hlim⟩ := hx.tendsto_subseq
    exact ⟨x, hxA, ψ, hψ, hlim⟩

end Lemma_A2_2
