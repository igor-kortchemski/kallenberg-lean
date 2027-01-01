/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Kernel.WithDensity
public import Kallenberg.Internal.Measure.Groups

/-! # Measurable groups, actions and invariant measures

[kallenberg2021], 3.10 and 3.11.

Groups and actions are measurable, without a topology, and an invariant measure on the group is an
explicit argument. The last statements compare this setting with Haar measures on topological
groups. -/

@[expose] public section

open scoped Classical ENNReal NNReal Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option warn.classDefReducibility false
open Set Filter Function
open ProbabilityTheory

namespace MeasureTheory

variable {G S T : Type*} [Group G] [MeasurableSpace G]
  [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]

/-- The diagonal action on a product has a jointly measurable action map. This supplies the
product action used before [kallenberg2021], Lemma 3.11. -/
@[to_additive _root_.Prod.measurableVAdd₂]
instance _root_.Prod.measurableSMul₂ {G S T : Type*} [SMul G S] [SMul G T]
    [MeasurableSpace G] [MeasurableSpace S] [MeasurableSpace T]
    [MeasurableSMul₂ G S] [MeasurableSMul₂ G T] : MeasurableSMul₂ G (S × T) where
  measurable_smul := by
    have hS : Measurable (Function.uncurry (· • ·) : G × S → S) :=
      MeasurableSMul₂.measurable_smul
    have hT : Measurable (Function.uncurry (· • ·) : G × T → T) :=
      MeasurableSMul₂.measurable_smul
    exact (hS.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (hT.comp (measurable_fst.prodMk measurable_snd.snd))
/-- Pushforward along an orbit map is a measurable function of its base point, for an s-finite
measure. This is the kernel formulation of the orbit measures before [kallenberg2021], Lemma
3.11. -/
theorem Measure.measurable_map_smul_const (lam : Measure G) [SFinite lam] :
    Measurable fun s : S ↦ lam.map (· • s) := by
  let κ : Kernel S S := ((Kernel.const S lam) ×ₖ Kernel.id).map (Function.uncurry (· • ·))
  convert κ.measurable using 1
  funext s
  change lam.map (· • s) =
    ((Kernel.const S lam ×ₖ Kernel.id).map (Function.uncurry (· • ·))) s
  rw [Kernel.map_apply _ (MeasurableSMul₂.measurable_smul (M := G) (α := S))]
  simp only [Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply, Measure.prod_dirac]
  rw [Measure.map_map measurable_smul measurable_prodMk_right]
  rfl

/-- The invariant σ-field of a measurable group action, from the discussion before
[kallenberg2021], Lemma 3.11. It consists of ambient measurable sets fixed by every shift. -/
@[instance_reducible]
def _root_.MeasurableSpace.invariantsSMul (G S : Type*) [Group G] [MulAction G S] [MeasurableSpace S] :
    MeasurableSpace S :=
  ⨅ r : G, MeasurableSpace.invariants (r • · : S → S)

/-- The measurable sets of `invariantsSMul` are exactly the strictly invariant measurable sets,
in the terminology before [kallenberg2021], Lemma 3.11. -/
theorem _root_.MeasurableSpace.measurableSet_invariantsSMul {I : Set S} :
    MeasurableSet[MeasurableSpace.invariantsSMul G S] I ↔
      MeasurableSet I ∧ ∀ r : G, (r • ·) ⁻¹' I = I := by
  constructor
  · intro h
    have hr (r : G) := MeasurableSpace.measurableSet_iInf.mp h r
    exact ⟨(hr 1).1, fun r ↦ (hr r).2⟩
  · rintro ⟨hI, h⟩
    exact MeasurableSpace.measurableSet_iInf.mpr (fun r ↦ ⟨hI, h r⟩)

/-- Ergodicity in the strict-invariant-set sense of [kallenberg2021], before Lemma 3.11. Unlike
`ErgodicSMul`, this predicate does not itself assume invariance of the measure. -/
def Measure.IsErgodicOnInvariantSets (G : Type*) [SMul G S] (ν : Measure S) : Prop :=
  ∀ ⦃I : Set S⦄, MeasurableSet I → (∀ r : G, (r • ·) ⁻¹' I = I) → ν I = 0 ∨ ν Iᶜ = 0

/-- Mathlib's ergodic group action implies the book's strict-invariant-set predicate defined
before [kallenberg2021], Lemma 3.11. -/
theorem Measure.IsErgodicOnInvariantSets.of_ergodicSMul (ν : Measure S)
    [ErgodicSMul G S ν] : ν.IsErgodicOnInvariantSets G := by
  intro I hI hInv
  have h : Filter.EventuallyEmptyOrUniv I (ae ν) :=
    aeconst_of_forall_preimage_smul_ae_eq G hI.nullMeasurableSet (fun r ↦ (hInv r).eventuallyEq)
  rw [eventuallyEmptyOrUniv_iff'] at h
  rcases h with h | h
  · exact Or.inl (ae_eq_empty.mp h)
  · exact Or.inr (ae_eq_empty.mp (by simpa only [compl_univ] using h.compl))

/-- A normalizing function for a measurable action, as in [kallenberg2021], before Lemma 3.11.
The book calls the action proper when such a function exists. -/
structure Measure.IsNormalizing (lam : Measure G) (g : S → ℝ≥0) : Prop where
  measurable : Measurable g
  pos : ∀ s, 0 < g s
  lintegral_lt_top : ∀ s, ∫⁻ r, (g (r • s) : ℝ≥0∞) ∂lam < ∞

/-- The proposition that an action is proper in the measure-theoretic sense of
[kallenberg2021], before Lemma 3.11. -/
def Measure.HasNormalizing (lam : Measure G) (S : Type*) [MeasurableSpace S] [MulAction G S] : Prop :=
  ∃ g : S → ℝ≥0, lam.IsNormalizing g

/-- A proof that a normalizing function exists, from [kallenberg2021], Theorem 3.11's proper-action
hypothesis. -/
theorem Measure.HasNormalizing.intro {lam : Measure G} {g : S → ℝ≥0}
    (hg : lam.IsNormalizing g) : lam.HasNormalizing S :=
  ⟨g, hg⟩

/-- The unnormalizing orbit kernel obtained by pushing an s-finite measure from the group to each
orbit. Its construction is used before [kallenberg2021], Lemma 3.11. -/
noncomputable def Measure.rawOrbitKernel (lam : Measure G) [SFinite lam] : Kernel S S :=
  ((Kernel.const S lam) ×ₖ Kernel.id).map (Function.uncurry (· • ·))

theorem Measure.rawOrbitKernel_apply (lam : Measure G) [SFinite lam] (s : S) :
    lam.rawOrbitKernel s = lam.map (· • s) := by
  rw [rawOrbitKernel, Kernel.map_apply _
    (MeasurableSMul₂.measurable_smul (M := G) (α := S))]
  simp only [Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply, Measure.prod_dirac]
  rw [Measure.map_map (MeasurableSMul₂.measurable_smul (M := G) (α := S))
    measurable_prodMk_right]
  rfl

instance Measure.rawOrbitKernel.instIsSFiniteKernel (lam : Measure G) [SFinite lam] :
    ProbabilityTheory.IsSFiniteKernel (Measure.rawOrbitKernel (S := S) lam) := by
  unfold Measure.rawOrbitKernel
  exact ProbabilityTheory.Kernel.IsSFiniteKernel.map
    ((Kernel.const S lam) ×ₖ (Kernel.id : Kernel S S))
    (Function.uncurry (· • ·) : G × S → S)

/-- The normalized orbit kernel of [kallenberg2021], before Lemma 3.11. It is defined by the
normalizing density when a proof `IsNormalizing` is supplied; outside that domain it is the zero
kernel. This totalization keeps the kernel measurable for every function `g`. -/
noncomputable def Measure.orbitKernel (lam : Measure G) [SFinite lam] (g : S → ℝ≥0) :
    Kernel S S :=
  if _hg : lam.IsNormalizing g then
    (Measure.rawOrbitKernel (S := S) lam).withDensity (fun s _ ↦ ((∫⁻ r, g (r • s) ∂lam)⁻¹).toNNReal)
  else 0

theorem Measure.measurable_orbitDensity (lam : Measure G) [SFinite lam] {g : S → ℝ≥0}
    (hg : Measurable g) :
    Measurable (Function.uncurry fun s : S ↦ fun _ : S ↦ ((∫⁻ r, g (r • s) ∂lam)⁻¹).toNNReal) := by
  have hact : Measurable (Function.uncurry (· • ·) : G × S → S) :=
    MeasurableSMul₂.measurable_smul
  have hgr : Measurable (fun p : G × S ↦ (g (p.1 • p.2) : ℝ≥0∞)) :=
    (hg.comp hact).coe_nnreal_ennreal
  have h : Measurable fun s : S ↦ ∫⁻ r, g (r • s) ∂lam := by
    exact Measurable.lintegral_kernel_prod_left (κ := Kernel.const S lam) hgr
  exact (ENNReal.measurable_toNNReal.comp h.inv).comp measurable_fst

theorem Measure.orbitKernel_apply (lam : Measure G) [SFinite lam] {g : S → ℝ≥0}
    (hg : lam.IsNormalizing g) (s : S) :
    lam.orbitKernel g s = (∫⁻ r, g (r • s) ∂lam)⁻¹ • lam.map (· • s) := by
  have hmeas := Measure.measurable_orbitDensity lam hg.measurable
  simp only [orbitKernel, hg, ↓reduceDIte]
  rw [Kernel.withDensity_apply _ (by exact hmeas.coe_nnreal_ennreal),
    rawOrbitKernel_apply, withDensity_const]
  by_cases h0 : (∫⁻ r, (g (r • s) : ℝ≥0∞) ∂lam) = 0
  · have hgs : Measurable fun r : G ↦ (g (r • s) : ℝ≥0∞) :=
      (hg.measurable.comp (measurable_smul_const s)).coe_nnreal_ennreal
    have hlam : lam = 0 := by
      rw [lintegral_eq_zero_iff hgs] at h0
      have hF : ∀ᵐ r ∂lam, False :=
        h0.mono fun r hr ↦ (hg.pos (r • s)).ne' (by simpa using hr)
      exact ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hF)
    subst hlam
    simp
  · rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 h0)]

theorem Measure.orbitKernel_of_not_normalizing (lam : Measure G) [SFinite lam] {g : S → ℝ≥0}
    (hg : ¬lam.IsNormalizing g) : lam.orbitKernel g = 0 := by
  simp [orbitKernel, hg]

/-- Invariance of the orbit kernel's normalizing integral under multiplication by a positive finite
constant, used to state scale independence before [kallenberg2021], Lemma 3.11. -/
theorem Measure.orbitKernel_smul (lam : Measure G) [SFinite lam] {g : S → ℝ≥0}
    (hg : lam.IsNormalizing g) {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞) :
    (c • lam).orbitKernel g = lam.orbitKernel g := by
  have hg' : (c • lam).IsNormalizing g := ⟨hg.measurable, hg.pos, fun s ↦ by
    simp only [lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (hg.lintegral_lt_top s)⟩
  refine Kernel.ext fun s ↦ ?_
  rw [orbitKernel_apply _ hg', orbitKernel_apply _ hg,
    Measure.map_smul _ (measurable_smul_const s).aemeasurable]
  simp only [lintegral_smul_measure, smul_eq_mul, smul_smul]
  congr 1
  rw [ENNReal.mul_inv (Or.inl hc₀) (Or.inl hc), mul_comm c⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hc₀ hc, mul_one]

/-- The normalizing function has integral one against each normalized orbit measure, as before
[kallenberg2021], Lemma 3.11. -/
theorem Measure.lintegral_orbitKernel (lam : Measure G) [SFinite lam] [NeZero lam]
    {g : S → ℝ≥0} (hg : lam.IsNormalizing g) (s : S) :
    ∫⁻ s', g s' ∂(lam.orbitKernel g s) = 1 := by
  have hgs : Measurable fun r : G ↦ (g (r • s) : ℝ≥0∞) :=
    (hg.measurable.comp (measurable_smul_const s)).coe_nnreal_ennreal
  have hx0 : (∫⁻ r, (g (r • s) : ℝ≥0∞) ∂lam) ≠ 0 := by
    intro h0
    rw [lintegral_eq_zero_iff hgs] at h0
    have hF : ∀ᵐ r ∂lam, False :=
      h0.mono fun r hr ↦ (hg.pos (r • s)).ne' (by simpa using hr)
    exact NeZero.ne lam (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 hF))
  rw [orbitKernel_apply _ hg, lintegral_smul_measure, smul_eq_mul,
    lintegral_map hg.measurable.coe_nnreal_ennreal (measurable_smul_const s)]
  exact ENNReal.inv_mul_cancel hx0 (hg.lintegral_lt_top s).ne

/-- The normalized orbit kernel is s-finite, including its documented zero junk-value branch. -/
instance Measure.orbitKernel.instIsSFiniteKernel (lam : Measure G) [SFinite lam]
    (g : S → ℝ≥0) : ProbabilityTheory.IsSFiniteKernel (lam.orbitKernel g) := by
  rw [orbitKernel]
  split_ifs <;> infer_instance

end MeasureTheory

namespace ProbabilityTheory.Kernel

/-- A kernel is equivariant for group actions on its source and target. This is the invariant-kernel
condition stated after [kallenberg2021], Theorem 3.12. -/
def IsEquivariant (G : Type*) {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [Group G] [MulAction G S] [MulAction G T] (κ : Kernel S T) : Prop :=
  ∀ (r : G) (s : S), κ (r • s) = (κ s).map (r • ·)

end ProbabilityTheory.Kernel

namespace MeasureTheory

variable {G S T : Type*} [Group G] [MeasurableSpace G]
  [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]

section Modular

variable [MeasurableMul₂ G] [MeasurableInv G]
variable (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam]

theorem sigmaFinite_map_mul_right (r : G) : SigmaFinite (lam.map (· * r)) := by
  let e : G ≃ᵐ G := MeasurableEquiv.mulRight r
  have h : SigmaFinite (lam.map e) := e.sigmaFinite_map
  exact h

attribute [local instance] sigmaFinite_map_mul_right

theorem modularSum_ne_zero (r : G) : lam + lam.map (· * r) ≠ 0 := by
  intro h
  have heval := congrArg (fun μ : Measure G ↦ μ Set.univ) h
  simp only [Measure.coe_add, Pi.add_apply, Measure.coe_zero, Pi.zero_apply,
    add_eq_zero] at heval
  exact NeZero.ne lam (Measure.measure_univ_eq_zero.mp heval.1)

/-- Auxiliary for `Measure.modularHom`: an index of a spanning set of `lam + lam.map (· * r)` of
positive measure. -/
noncomputable def modularRefIndex (r : G) : ℕ :=
  ((Measure.exists_measure_inter_spanningSets_pos
    (μ := lam + lam.map (· * r)) Set.univ).2
      (Measure.measure_univ_pos.mpr (modularSum_ne_zero lam r))).choose

/-- Auxiliary for `Measure.modularHom`: a measurable set of finite, positive `lam`-measure. -/
noncomputable def modularRefSet (r : G) : Set G :=
  Set.univ ∩ spanningSets (lam + lam.map (· * r)) (modularRefIndex lam r)

theorem modularRefSet_spec (r : G) :
    0 < (lam + lam.map (· * r)) (modularRefSet lam r) :=
  Classical.choose_spec ((Measure.exists_measure_inter_spanningSets_pos
    (μ := lam + lam.map (· * r)) Set.univ).2
      (Measure.measure_univ_pos.mpr (modularSum_ne_zero lam r)))

theorem modularRefSet_sum_ne_top (r : G) :
    (lam + lam.map (· * r)) (modularRefSet lam r) ≠ ∞ :=
  (measure_mono Set.inter_subset_right).trans_lt
    (measure_spanningSets_lt_top (lam + lam.map (· * r)) (modularRefIndex lam r)) |>.ne

theorem measurableSet_modularRefSet (r : G) : MeasurableSet (modularRefSet lam r) :=
  MeasurableSet.inter MeasurableSet.univ (measurableSet_spanningSets _ _)

theorem map_mul_right_ne_zero (r : G) : lam.map (· * r) ≠ 0 :=
  (Measure.map_ne_zero_iff (measurable_mul_const r).aemeasurable).mpr (NeZero.ne lam)

theorem modularRefSet_pos (r : G) : 0 < lam (modularRefSet lam r) := by
  by_contra h
  have hzero : lam (modularRefSet lam r) = 0 := le_antisymm (le_of_not_gt h) bot_le
  have hAC : lam.map (· * r) ≪ lam :=
    absolutelyContinuous_of_isMulLeftInvariant (lam.map (· * r)) lam (NeZero.ne lam)
  have hmapzero : lam.map (· * r) (modularRefSet lam r) = 0 := hAC hzero
  have hpos := modularRefSet_spec lam r
  simp only [Measure.coe_add, Pi.add_apply, hzero, hmapzero, add_zero, lt_self_iff_false] at hpos

theorem modularRefSet_ne_zero (r : G) : lam (modularRefSet lam r) ≠ 0 :=
  (modularRefSet_pos lam r).ne'

theorem modularRefSet_ne_top (r : G) : lam (modularRefSet lam r) ≠ ∞ :=
  ne_top_of_le_ne_top (modularRefSet_sum_ne_top lam r) (by
    simp only [Measure.coe_add, Pi.add_apply]
    exact le_add_right le_rfl)

theorem measure_map_modularRefSet_ne_top (r : G) :
    lam.map (· * r) (modularRefSet lam r) ≠ ∞ :=
  ne_top_of_le_ne_top (modularRefSet_sum_ne_top lam r) (by
    simp only [Measure.coe_add, Pi.add_apply]
    exact le_add_left le_rfl)

/-- Auxiliary for `Measure.modularHom`: the ratio `lam.map (· * r) / lam` on `modularRefSet`. -/
noncomputable def modularScale (r : G) : ℝ≥0 :=
  (((lam.map (· * r)) (modularRefSet lam r)) / lam (modularRefSet lam r)).toNNReal

theorem map_mul_right_eq_modularScale_smul (r : G) :
    lam.map (· * r) = modularScale lam r • lam := by
  have h := measure_eq_div_smul (lam.map (· * r)) lam (modularRefSet_ne_zero lam r)
    (modularRefSet_ne_top lam r)
  rw [h]
  congr 1
  exact (ENNReal.coe_toNNReal (ENNReal.div_ne_top
    (measure_map_modularRefSet_ne_top lam r) (modularRefSet_ne_zero lam r))).symm

theorem modularScale_unique {r : G} {c : ℝ≥0}
    (h : lam.map (· * r) = c • lam) : c = modularScale lam r := by
  have h' := congrArg (fun μ : Measure G ↦ μ (modularRefSet lam r))
    (h.symm.trans (map_mul_right_eq_modularScale_smul lam r))
  change (c : ℝ≥0∞) * lam (modularRefSet lam r) =
    (modularScale lam r : ℝ≥0∞) * lam (modularRefSet lam r) at h'
  apply ENNReal.coe_injective
  exact (ENNReal.mul_le_mul_iff_left (modularRefSet_ne_zero lam r)
    (modularRefSet_ne_top lam r)).1 h'.le |>.antisymm
      ((ENNReal.mul_le_mul_iff_left (modularRefSet_ne_zero lam r)
        (modularRefSet_ne_top lam r)).1 h'.ge)

/-- The measurable-group modular homomorphism of [kallenberg2021], Theorem 3.10 (iii), valued in
nonnegative reals. Its specification identifies right-pushforward by `r` with scalar multiplication
by its value at `r`. -/
noncomputable def Measure.modularHom : G →* ℝ≥0 where
  toFun r := modularScale lam r
  map_one' := by
    symm
    apply modularScale_unique lam
    simp
  map_mul' r q := by
    symm
    apply modularScale_unique lam
    calc
      lam.map (· * (r * q)) = (lam.map (· * r)).map (· * q) := by
        rw [Measure.map_map (measurable_mul_const q) (measurable_mul_const r)]
        congr 1
        funext x
        simp [mul_assoc]
      _ = (modularScale lam r • lam).map (· * q) := by
        rw [map_mul_right_eq_modularScale_smul lam r]
      _ = modularScale lam r • lam.map (· * q) :=
        Measure.map_smul _ (measurable_mul_const q).aemeasurable
      _ = modularScale lam r • modularScale lam q • lam := by
        rw [map_mul_right_eq_modularScale_smul lam q]
      _ = (modularScale lam r * modularScale lam q) • lam := by
        rw [smul_smul]

/-- Right pushforward is multiplication by the modular homomorphism. This is the second formula of
[kallenberg2021], Theorem 3.10 (iii), in map form. -/
theorem Measure.map_mul_right_eq_modularHom_smul (r : G) :
    lam.map (· * r) = lam.modularHom r • lam :=
  map_mul_right_eq_modularScale_smul lam r

/-- The modular homomorphism is measurable, as asserted in [kallenberg2021], Theorem 3.10 (iii). -/
theorem Measure.measurable_modularHom : Measurable lam.modularHom := by
  have hA : MeasurableSet (modularRefSet lam 1) := measurableSet_modularRefSet lam 1
  have h0 : lam (modularRefSet lam 1) ≠ 0 := modularRefSet_ne_zero lam 1
  have htop : lam (modularRefSet lam 1) ≠ ∞ := modularRefSet_ne_top lam 1
  have key : ∀ r, lam.modularHom r =
      (lam ((fun y ↦ y * r) ⁻¹' modularRefSet lam 1) / lam (modularRefSet lam 1)).toNNReal := by
    intro r
    have h := congrArg (fun μ : Measure G ↦ μ (modularRefSet lam 1))
      (lam.map_mul_right_eq_modularHom_smul r)
    simp only [Measure.map_apply (measurable_mul_const r) hA, Measure.smul_apply,
      Measure.nnreal_smul_coe_apply] at h
    rw [h, ENNReal.mul_div_cancel_right h0 htop, ENNReal.toNNReal_coe]
  have h1 := measurable_measure_mul_right lam hA
  have hm : Measurable fun r : G ↦
      (lam ((fun y ↦ y * r) ⁻¹' modularRefSet lam 1) / lam (modularRefSet lam 1)).toNNReal :=
    ENNReal.measurable_toNNReal.comp
      (by simpa only [div_eq_mul_inv] using h1.mul_const (lam (modularRefSet lam 1))⁻¹)
  rw [show (⇑lam.modularHom) = _ from funext key]
  exact hm

/-- The modular homomorphism is strictly positive at every group element, for a nonzero Haar
measure in [kallenberg2021], Theorem 3.10. -/
theorem Measure.modularHom_pos (r : G) : 0 < lam.modularHom r := by
  rw [pos_iff_ne_zero]
  intro h
  apply map_mul_right_ne_zero lam r
  rw [lam.map_mul_right_eq_modularHom_smul r, h, zero_smul]

/-- The reflected Haar measure has the modular homomorphism as density, the first formula of
[kallenberg2021], Theorem 3.10 (iii). -/
theorem Measure.inv_eq_withDensity_modularHom :
    lam.inv = lam.withDensity (fun r ↦ (lam.modularHom r : ℝ≥0∞)) := by
  have hs : MeasurableSet (modularRefSet lam 1) := measurableSet_modularRefSet lam 1
  have h0 : lam (modularRefSet lam 1) ≠ 0 := modularRefSet_ne_zero lam 1
  have ht : lam (modularRefSet lam 1) ≠ ∞ := modularRefSet_ne_top lam 1
  have hshift : ∀ y : G, lam ((· * y⁻¹) ⁻¹' modularRefSet lam 1) =
      (lam.modularHom y : ℝ≥0∞)⁻¹ * lam (modularRefSet lam 1) := by
    intro y
    have h := congrArg (fun μ : Measure G ↦ μ (modularRefSet lam 1))
      (lam.map_mul_right_eq_modularHom_smul y⁻¹)
    simp only [Measure.map_apply (measurable_mul_const y⁻¹) hs, Measure.smul_apply,
      Measure.nnreal_smul_coe_apply, map_inv, ENNReal.coe_inv (lam.modularHom_pos y).ne'] at h
    exact h
  ext1 A hA
  have key := measure_lintegral_div_measure lam lam hs h0 ht (A⁻¹.indicator fun _ ↦ 1)
    (measurable_const.indicator hA.inv)
  rw [lintegral_indicator hA.inv, setLIntegral_one, ← lintegral_const_mul' _ _ ht] at key
  rw [Measure.inv_apply, ← key, withDensity_apply _ hA, ← lintegral_indicator hA]
  refine lintegral_congr fun y ↦ ?_
  rw [hshift y]
  by_cases hy : y ∈ A
  · have hy' : y⁻¹ ∈ A⁻¹ := by simpa using hy
    simp only [Set.indicator_of_mem hy', Set.indicator_of_mem hy, one_div]
    rw [ENNReal.mul_inv (Or.inr ht) (Or.inr h0), inv_inv]
    calc lam (modularRefSet lam 1) * ((lam.modularHom y : ℝ≥0∞) * (lam (modularRefSet lam 1))⁻¹)
        = (lam.modularHom y : ℝ≥0∞) *
            (lam (modularRefSet lam 1) * (lam (modularRefSet lam 1))⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel h0 ht, mul_one]
  · have hy' : y⁻¹ ∉ A⁻¹ := by simpa using hy
    simp only [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy, ENNReal.zero_div,
      mul_zero]

/-- On a finite measurable group, the modular homomorphism is trivial and left Haar measure is also
right invariant; this is [kallenberg2021], Theorem 3.10 (iv). -/
theorem Measure.modularHom_eq_one_of_isFiniteMeasure [IsFiniteMeasure lam] :
    lam.modularHom = 1 ∧ IsMulRightInvariant lam ∧ lam.inv = lam := by
  have h0 : lam univ ≠ 0 := fun h ↦ NeZero.ne lam (Measure.measure_univ_eq_zero.mp h)
  have ht : lam univ ≠ ∞ := measure_ne_top lam univ
  have h1 : lam.modularHom = 1 := by
    ext r
    have h := congrArg (fun μ : Measure G ↦ μ univ) (lam.map_mul_right_eq_modularHom_smul r)
    simp only [Measure.map_apply (measurable_mul_const r) MeasurableSet.univ, preimage_univ,
      Measure.smul_apply, Measure.nnreal_smul_coe_apply] at h
    have h' : (lam.modularHom r : ℝ≥0∞) * lam univ = 1 * lam univ := by
      rw [one_mul]
      exact h.symm
    have h'' : (lam.modularHom r : ℝ≥0∞) = 1 :=
      ((ENNReal.mul_le_mul_iff_left h0 ht).1 h'.le).antisymm
        ((ENNReal.mul_le_mul_iff_left h0 ht).1 h'.ge)
    simpa using h''
  have hR : IsMulRightInvariant lam := ⟨fun r ↦ by
    rw [lam.map_mul_right_eq_modularHom_smul r, h1, MonoidHom.one_apply, one_smul]⟩
  refine ⟨h1, hR, ?_⟩
  have hinvuniv : lam.inv univ = lam univ := by rw [Measure.inv_apply, Set.inv_univ]
  have : IsFiniteMeasure lam.inv := ⟨by rw [hinvuniv]; exact measure_lt_top lam univ⟩
  rw [measure_eq_div_smul lam.inv lam (s := univ) h0 ht, hinvuniv, ENNReal.div_self h0 ht,
    one_smul]

end Modular

section AddModular

variable {A : Type*} [AddGroup A] [MeasurableSpace A] [MeasurableAdd₂ A] [MeasurableNeg A]
  (lam : Measure A) [SigmaFinite lam] [lam.IsAddLeftInvariant] [NeZero lam]
/-- The measurable structure of `A`, transported to `Multiplicative A` (local to the
construction of `Measure.addModularHom`). -/
local instance : MeasurableSpace (Multiplicative A) := inferInstanceAs (MeasurableSpace A)
local instance : MeasurableMul₂ (Multiplicative A) where
  measurable_mul := by
    change Measurable (fun p : A × A ↦ p.1 + p.2)
    exact measurable_add
local instance : MeasurableInv (Multiplicative A) where
  measurable_inv := by
    change Measurable (fun r : A ↦ -r)
    exact measurable_neg
local instance : SigmaFinite (lam : Measure (Multiplicative A)) := inferInstanceAs (SigmaFinite lam)
local instance : Measure.IsMulLeftInvariant (G := Multiplicative A) lam where
  map_mul_left_eq_self := by
    intro r
    change Measure.map (fun x : A ↦ r.toAdd + x) lam = lam
    exact Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := lam) r.toAdd
local instance : NeZero (lam : Measure (Multiplicative A)) := inferInstanceAs (NeZero lam)

/-- The additive Haar modular homomorphism, bundled on `Multiplicative A` so that its homomorphism
law is multiplicative. This is the additive form of [kallenberg2021], Theorem 3.10 (iii); unlike
`modularHom`, no automatic `to_additive` translation is used for the bundled map. -/
noncomputable def Measure.addModularHom : Multiplicative A →* ℝ≥0 := by
  let lamM : Measure (Multiplicative A) := lam
  let _ : SigmaFinite lamM := by
    change SigmaFinite lam
    infer_instance
  let _ : lamM.IsMulLeftInvariant := by
    change Measure.IsMulLeftInvariant (G := Multiplicative A) lam
    infer_instance
  let _ : NeZero lamM := by
    change NeZero lam
    infer_instance
  exact Measure.modularHom (G := Multiplicative A) lamM

/-- Right translation is scalar multiplication by the additive modular homomorphism. -/
theorem Measure.map_add_right_eq_addModularHom_smul (r : A) :
    lam.map (· + r) = Measure.addModularHom lam (Multiplicative.ofAdd r) • lam := by
  let lamM : Measure (Multiplicative A) := lam
  let _ : SigmaFinite lamM := by
    change SigmaFinite lam
    infer_instance
  let _ : lamM.IsMulLeftInvariant := by
    change Measure.IsMulLeftInvariant (G := Multiplicative A) lam
    infer_instance
  let _ : NeZero lamM := by
    change NeZero lam
    infer_instance
  exact Measure.map_mul_right_eq_modularHom_smul (G := Multiplicative A) lamM
    (Multiplicative.ofAdd r)

end AddModular

section HaarBridges

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [BorelSpace G]

/-- On an lcscH group, Mathlib's topological Haar predicate agrees with the abstract convention
before [kallenberg2021], Lemma 3.10: σ-finite, nonzero and left invariant. -/
theorem Measure.isHaarMeasure_iff (μ : Measure G) :
    IsHaarMeasure μ ↔ SigmaFinite μ ∧ μ.IsMulLeftInvariant ∧ μ ≠ 0 := by
  constructor
  · intro h
    refine ⟨inferInstance, inferInstance, fun h0 ↦ ?_⟩
    exact isOpen_univ.measure_ne_zero μ univ_nonempty (by simp [h0])
  · rintro ⟨hσ, hL, hμ0⟩
    obtain ⟨K₀⟩ : Nonempty (TopologicalSpace.PositiveCompacts G) := inferInstance
    have h2 : haarMeasure K₀ (K₀ : Set G) ≠ 0 := by rw [haarMeasure_self]; exact one_ne_zero
    have h3 : haarMeasure K₀ (K₀ : Set G) ≠ ∞ := by rw [haarMeasure_self]; exact ENNReal.one_ne_top
    have heq := measure_eq_div_smul μ (haarMeasure K₀) h2 h3
    generalize μ (K₀ : Set G) / haarMeasure K₀ (K₀ : Set G) = c at heq
    have hc0 : c ≠ 0 := by
      intro hc
      exact hμ0 (by rw [heq, hc, zero_smul])
    have hctop : c ≠ ∞ := by
      intro hc
      have hnull : ∀ n, haarMeasure K₀ (spanningSets μ n) = 0 := by
        intro n
        by_contra hne
        have h1 := measure_spanningSets_lt_top μ n
        have h2' := congrArg (fun m : Measure G ↦ m (spanningSets μ n)) heq
        simp only [Measure.smul_apply, smul_eq_mul] at h2'
        rw [h2', hc, ENNReal.top_mul hne] at h1
        exact lt_irrefl _ h1
      have hU : haarMeasure K₀ univ = 0 := by
        rw [← iUnion_spanningSets μ]
        exact measure_iUnion_null hnull
      exact isOpen_univ.measure_ne_zero (haarMeasure K₀) univ_nonempty hU
    rw [heq]
    exact IsHaarMeasure.smul (μ := haarMeasure K₀) hc0 hctop

/-- The topology-free modular homomorphism agrees with Mathlib's topological modular character on
an inner-regular Haar measure; both orient right-pushforward as in [kallenberg2021], Lemma 3.10. -/
theorem Measure.modularHom_eq_modularCharacter (lam : Measure G) [IsHaarMeasure lam]
    [InnerRegular lam] [NeZero lam] : lam.modularHom = modularCharacter := by
  refine MonoidHom.ext fun r ↦ ?_
  exact (modularScale_unique lam (map_right_mul_eq_modularCharacterFun_smul lam r)).symm

/-- An lcscH measurable group has standard Borel underlying measurable space, via its Polish
topology. This justifies the standard-Borel restriction in [kallenberg2021], Lemma 3.11. -/
theorem standardBorelSpace_of_lcscH : StandardBorelSpace G := by
  haveI := Kallenberg.Internal.Measure.polishSpace_of_locallyCompact G
  infer_instance

end HaarBridges

end MeasureTheory

namespace Kallenberg

open MeasureTheory
open ProbabilityTheory

variable {G S : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam]
  [MeasurableSpace S]

/-- [kallenberg2021], Theorem 3.10 (i): an s-finite measure invariant exactly under shifts of the
first product factor factors uniquely as Haar measure times an s-finite measure. -/
theorem _root_.MeasureTheory.Measure.existsUnique_sFinite_eq_prod_of_map_prodMap_mul_left_eq {μ : Measure (G × S)} [SFinite μ]
    (hμ : ∀ r : G, μ.map (Prod.map (r * ·) id) = μ) :
    ∃! ν : Measure S, SFinite ν ∧ μ = lam.prod ν := by
  have hA : MeasurableSet (modularRefSet lam 1) := measurableSet_modularRefSet lam 1
  have h0 : lam (modularRefSet lam 1) ≠ 0 := modularRefSet_ne_zero lam 1
  have ht : lam (modularRefSet lam 1) ≠ ∞ := modularRefSet_ne_top lam 1
  let k : G → ℝ≥0∞ := fun x ↦
    (lam (modularRefSet lam 1))⁻¹ * (modularRefSet lam 1).indicator 1 x⁻¹
  have hk : Measurable k :=
    ((measurable_one.indicator hA).comp measurable_inv).const_mul _
  have hk1 : ∀ x : G, ∫⁻ y, k (y⁻¹ * x) ∂lam = 1 := by
    intro x
    rw [← lintegral_mul_left_eq_self (μ := lam) (fun y ↦ k (y⁻¹ * x)) x]
    simp only [mul_inv_rev, inv_mul_cancel_right]
    show ∫⁻ y, (lam (modularRefSet lam 1))⁻¹ *
      (modularRefSet lam 1).indicator 1 y⁻¹⁻¹ ∂lam = 1
    simp only [inv_inv]
    rw [lintegral_const_mul _ (measurable_one.indicator hA), lintegral_indicator_one hA,
      ENNReal.inv_mul_cancel h0 ht]
  have hΔ : ∀ (x : G) (F : G → ℝ≥0∞), Measurable F →
      ∫⁻ y, F (y * x) ∂lam = (lam.modularHom x : ℝ≥0∞) * ∫⁻ y, F y ∂lam := by
    intro x F hF
    rw [← lintegral_map hF (measurable_mul_const x), lam.map_mul_right_eq_modularHom_smul x,
      ← Measure.coe_nnreal_smul, lintegral_smul_measure, smul_eq_mul]
  let W : G × S → ℝ≥0∞ := fun p ↦ k p.1 * (lam.modularHom p.1 : ℝ≥0∞)
  have hW : Measurable W :=
    (hk.comp measurable_fst).mul
      ((lam.measurable_modularHom.comp measurable_fst).coe_nnreal_ennreal)
  have main : ∀ f : G × S → ℝ≥0∞, Measurable f →
      ∫⁻ p, f p ∂μ = ∫⁻ p, W p * ∫⁻ y, f (y, p.2) ∂lam ∂μ := by
    intro f hf
    have hjoint : Measurable fun q : (G × S) × G ↦ f q.1 * k (q.2⁻¹ * q.1.1) :=
      (hf.comp measurable_fst).mul
        (hk.comp ((measurable_snd.inv).mul (measurable_fst.fst)))
    have hjoint' : Measurable fun q : G × (G × S) ↦ f (q.1 * q.2.1, q.2.2) * k q.2.1 :=
      (hf.comp ((measurable_fst.mul measurable_snd.fst).prodMk measurable_snd.snd)).mul
        (hk.comp measurable_snd.fst)
    calc ∫⁻ p, f p ∂μ = ∫⁻ p, ∫⁻ y, f p * k (y⁻¹ * p.1) ∂lam ∂μ := by
          refine lintegral_congr fun p ↦ ?_
          have hm : Measurable fun y : G ↦ k (y⁻¹ * p.1) := hk.comp (measurable_inv.mul_const _)
          rw [lintegral_const_mul _ hm, hk1, mul_one]
      _ = ∫⁻ y, ∫⁻ p, f p * k (y⁻¹ * p.1) ∂μ ∂lam :=
          lintegral_lintegral_swap (by exact hjoint.aemeasurable)
      _ = ∫⁻ y, ∫⁻ p, f (y * p.1, p.2) * k p.1 ∂μ ∂lam := by
          refine lintegral_congr fun y ↦ ?_
          have hT : Measurable (Prod.map (y * ·) (id : S → S)) :=
            (measurable_const_mul y).prodMap measurable_id
          have hF : Measurable fun p : G × S ↦ f p * k (y⁻¹ * p.1) :=
            hf.mul (hk.comp (measurable_const.mul measurable_fst))
          conv_lhs => rw [← hμ y]
          rw [lintegral_map hF hT]
          refine lintegral_congr fun p ↦ ?_
          show f (y * p.1, p.2) * k (y⁻¹ * (y * p.1)) = f (y * p.1, p.2) * k p.1
          rw [inv_mul_cancel_left]
      _ = ∫⁻ p, ∫⁻ y, f (y * p.1, p.2) * k p.1 ∂lam ∂μ :=
          lintegral_lintegral_swap (by exact hjoint'.aemeasurable)
      _ = ∫⁻ p, W p * ∫⁻ y, f (y, p.2) ∂lam ∂μ := by
          refine lintegral_congr fun p ↦ ?_
          have hF : Measurable fun y : G ↦ f (y, p.2) := hf.comp (measurable_id.prodMk measurable_const)
          have hF' : Measurable fun y : G ↦ f (y * p.1, p.2) :=
            hf.comp ((measurable_mul_const p.1).prodMk measurable_const)
          rw [lintegral_mul_const _ hF', hΔ p.1 _ hF]
          show (lam.modularHom p.1 : ℝ≥0∞) * (∫⁻ y, f (y, p.2) ∂lam) * k p.1 =
            k p.1 * (lam.modularHom p.1 : ℝ≥0∞) * ∫⁻ y, f (y, p.2) ∂lam
          ring
  have main_eq : μ = lam.prod ((μ.withDensity W).map Prod.snd) := by
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    have hG : Measurable fun s : S ↦ ∫⁻ y, f (y, s) ∂lam := hf.lintegral_prod_left'
    have hG2 : Measurable fun p : G × S ↦ ∫⁻ y, f (y, p.2) ∂lam := hG.comp measurable_snd
    rw [main f hf, lintegral_prod_symm f hf.aemeasurable, lintegral_map hG measurable_snd,
      lintegral_withDensity_eq_lintegral_mul μ hW hG2]
    try rfl
  refine ⟨(μ.withDensity W).map Prod.snd, ⟨inferInstance, main_eq⟩, ?_⟩
  · rintro ν' ⟨hν', h'⟩
    refine Measure.ext fun B _ ↦ ?_
    have e : ν' B * lam (modularRefSet lam 1) =
        (μ.withDensity W).map Prod.snd B * lam (modularRefSet lam 1) := by
      calc ν' B * lam (modularRefSet lam 1) = (lam.prod ν') (modularRefSet lam 1 ×ˢ B) := by
            rw [Measure.prod_prod, mul_comm]
        _ = (lam.prod ((μ.withDensity W).map Prod.snd)) (modularRefSet lam 1 ×ˢ B) := by
            rw [← h', ← main_eq]
        _ = _ := by rw [Measure.prod_prod, mul_comm]
    exact le_antisymm ((ENNReal.mul_le_mul_iff_left h0 ht).1 e.le)
      ((ENNReal.mul_le_mul_iff_left h0 ht).1 e.ge)

/-- [kallenberg2021], Theorem 3.10 (ii): the factors in Theorem 3.10 (i) are simultaneously
σ-finite. -/
theorem _root_.MeasureTheory.Measure.sigmaFinite_iff_sigmaFinite_right_of_eq_prod {μ : Measure (G × S)} {ν : Measure S}
    [SFinite ν] (h : μ = lam.prod ν) : SigmaFinite μ ↔ SigmaFinite ν := by
  subst h
  constructor
  · intro hμ
    have hA : MeasurableSet (modularRefSet lam 1) := measurableSet_modularRefSet lam 1
    have hA0 : lam (modularRefSet lam 1) ≠ 0 := modularRefSet_ne_zero lam 1
    let D : ℕ → Set (G × S) := fun n ↦
      (modularRefSet lam 1 ×ˢ univ) ∩ spanningSets (lam.prod ν) n
    have hD : ∀ n, MeasurableSet (D n) := fun n ↦
      (hA.prod MeasurableSet.univ).inter (measurableSet_spanningSets _ n)
    let f : ℕ → S → ℝ≥0∞ := fun n y ↦ lam ((fun x ↦ (x, y)) ⁻¹' D n)
    have hf : ∀ n, Measurable (f n) := fun n ↦ measurable_measure_prodMk_right (hD n)
    have hfint : ∀ n, ∫⁻ y, f n y ∂ν < ∞ := by
      intro n
      rw [← Measure.prod_apply_symm (hD n)]
      exact (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top _ n)
    let B : ℕ × ℕ → Set S := fun p ↦ {y | ((p.2 : ℝ≥0∞) + 1)⁻¹ ≤ f p.1 y}
    refine Measure.sigmaFinite_of_countable (S := range B) (countable_range B) ?_ ?_
    · rintro _ ⟨⟨n, k⟩, rfl⟩
      have hε0 : ((k : ℝ≥0∞) + 1)⁻¹ ≠ 0 := by simp
      have hεt : ((k : ℝ≥0∞) + 1)⁻¹ ≠ ∞ := by simp
      exact (meas_ge_le_lintegral_div (hf n).aemeasurable hε0 hεt).trans_lt
        (ENNReal.div_lt_top (hfint n).ne hε0)
    · rw [sUnion_range, eq_univ_iff_forall]
      intro y
      have hcov : modularRefSet lam 1 ⊆ ⋃ n, (fun x ↦ (x, y)) ⁻¹' D n := by
        intro x hx
        have hxy : (x, y) ∈ ⋃ n, spanningSets (lam.prod ν) n := by
          rw [iUnion_spanningSets]; trivial
        obtain ⟨n, hn⟩ := mem_iUnion.1 hxy
        exact mem_iUnion.2 ⟨n, ⟨⟨hx, trivial⟩, hn⟩⟩
      have hpos : ∃ n, f n y ≠ 0 := by
        by_contra hcon
        simp only [not_exists, ne_eq, not_not] at hcon
        exact hA0 (measure_mono_null hcov (measure_iUnion_null hcon))
      obtain ⟨n, hn⟩ := hpos
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hn
      exact mem_iUnion.2 ⟨(n, k), (ENNReal.inv_le_inv.2 le_self_add).trans hk.le⟩
  · intro hν
    infer_instance

/-- [kallenberg2021], Theorem 3.10 (iii), collecting the modular homomorphism's map, positivity,
reflection and right-translation formulas. -/
theorem _root_.MeasureTheory.Measure.modularHom_spec : Measurable lam.modularHom ∧ (∀ r, 0 < lam.modularHom r) ∧
    lam.inv = lam.withDensity (fun r ↦ (lam.modularHom r : ℝ≥0∞)) ∧
      ∀ r, lam.map (· * r) = lam.modularHom r • lam := by
  exact ⟨lam.measurable_modularHom, lam.modularHom_pos,
    lam.inv_eq_withDensity_modularHom, lam.map_mul_right_eq_modularHom_smul⟩

/-- [kallenberg2021], Lemma 3.11: normalized orbit measures are σ-finite,
constant on orbits, invariant under shifts, and unchanged by moving the base point along its orbit.
Their normalizing integral is one by `MeasureTheory.Measure.lintegral_orbitKernel`.
The singularity assertion is deliberately separate because it needs stronger hypotheses. -/
theorem _root_.MeasureTheory.Measure.IsNormalizing.orbitKernel_spec [MulAction G S] [MeasurableSMul₂ G S] {g : S → ℝ≥0}
    (hg : lam.IsNormalizing g) :
    (∀ s : S, SigmaFinite (lam.orbitKernel g s)) ∧
      (∀ (s s' : S), (∃ r : G, r • s = s') → lam.orbitKernel g s = lam.orbitKernel g s') ∧
      (∀ (r : G) (s : S), (lam.orbitKernel g s).map (fun x : S ↦ r • x) = lam.orbitKernel g s) ∧
      (∀ (r : G) (s : S), lam.orbitKernel g (r • s) = lam.orbitKernel g s) := by
  have ha : ∀ s : S, SigmaFinite (lam.orbitKernel g s) := by
    intro s
    have h1 := Measure.lintegral_orbitKernel lam hg s
    let B : ℕ → Set S := fun k ↦ {y | ((k : ℝ≥0∞) + 1)⁻¹ ≤ (g y : ℝ≥0∞)}
    refine Measure.sigmaFinite_of_countable (S := range B) (countable_range B) ?_ ?_
    · rintro _ ⟨k, rfl⟩
      have hε0 : ((k : ℝ≥0∞) + 1)⁻¹ ≠ 0 := by simp
      have hεt : ((k : ℝ≥0∞) + 1)⁻¹ ≠ ∞ := by simp
      refine (meas_ge_le_lintegral_div hg.measurable.coe_nnreal_ennreal.aemeasurable
        hε0 hεt).trans_lt ?_
      rw [h1]
      exact ENNReal.div_lt_top ENNReal.one_ne_top hε0
    · rw [sUnion_range, eq_univ_iff_forall]
      intro y
      have hy : (g y : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (hg.pos y).ne'
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hy
      exact mem_iUnion.2 ⟨k, (ENNReal.inv_le_inv.2 le_self_add).trans hk.le⟩
  have hmap : ∀ (r : G) (s : S),
      lam.map (· • (r • s)) = (lam.modularHom r : ℝ≥0∞) • lam.map (· • s) := by
    intro r s
    calc lam.map (· • (r • s)) = (lam.map (· * r)).map (· • s) := by
          rw [Measure.map_map (measurable_smul_const s) (measurable_mul_const r)]
          congr 1
          funext q
          simp [mul_smul]
      _ = (lam.modularHom r : ℝ≥0∞) • lam.map (· • s) := by
          rw [lam.map_mul_right_eq_modularHom_smul r, ← Measure.coe_nnreal_smul,
            Measure.map_smul _ (measurable_smul_const s).aemeasurable]
  have hint : ∀ (r : G) (s : S), ∫⁻ q, (g (q • (r • s)) : ℝ≥0∞) ∂lam =
      (lam.modularHom r : ℝ≥0∞) * ∫⁻ q, (g (q • s) : ℝ≥0∞) ∂lam := by
    intro r s
    calc ∫⁻ q, (g (q • (r • s)) : ℝ≥0∞) ∂lam
          = ∫⁻ y, (g y : ℝ≥0∞) ∂(lam.map (· • (r • s))) := by
          rw [lintegral_map hg.measurable.coe_nnreal_ennreal (measurable_smul_const _)]
      _ = _ := by
          rw [hmap, lintegral_smul_measure, smul_eq_mul,
            lintegral_map hg.measurable.coe_nnreal_ennreal (measurable_smul_const s)]
  have hd : ∀ (r : G) (s : S), lam.orbitKernel g (r • s) = lam.orbitKernel g s := by
    intro r s
    rw [Measure.orbitKernel_apply lam hg, Measure.orbitKernel_apply lam hg, hmap, hint, smul_smul]
    congr 1
    have hΔ0 : (lam.modularHom r : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.2 (lam.modularHom_pos r).ne'
    have hΔt : (lam.modularHom r : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    rw [ENNReal.mul_inv (Or.inl hΔ0) (Or.inl hΔt)]
    calc _ = (∫⁻ q, (g (q • s) : ℝ≥0∞) ∂lam)⁻¹ *
          ((lam.modularHom r : ℝ≥0∞)⁻¹ * lam.modularHom r) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hΔ0 hΔt, mul_one]
  have hc : ∀ (r : G) (s : S),
      (lam.orbitKernel g s).map (fun x : S ↦ r • x) = lam.orbitKernel g s := by
    intro r s
    rw [Measure.orbitKernel_apply lam hg, Measure.map_smul _ (measurable_const_smul r).aemeasurable,
      Measure.map_map (measurable_const_smul r) (measurable_smul_const s)]
    congr 1
    calc lam.map ((fun x : S ↦ r • x) ∘ (· • s)) = (lam.map (r * ·)).map (· • s) := by
          rw [Measure.map_map (measurable_smul_const s) (measurable_const_mul r)]
          congr 1
          funext q
          simp [mul_smul]
      _ = lam.map (· • s) := by rw [map_mul_left_eq_self]
  refine ⟨ha, ?_, hc, hd⟩
  rintro s s' ⟨r, rfl⟩
  exact (hd r s).symm

/-- [kallenberg2021], Lemma 3.11 (singularity clause), presently a standard-Borel special case:
normalized orbit measures based at different orbits are mutually singular. -/
theorem _root_.MeasureTheory.Measure.IsNormalizing.orbitKernel_mutuallySingular [MulAction G S] [MeasurableSMul₂ G S]
    [StandardBorelSpace G] [StandardBorelSpace S] {g : S → ℝ≥0}
    (hg : lam.IsNormalizing g) {s s' : S} (h : s' ∉ MulAction.orbit G s) :
    lam.orbitKernel g s ⟂ₘ lam.orbitKernel g s' := by
  have hrange : ∀ (t : S) (μ : Measure S) [SFinite μ],
      NullMeasurableSet (MulAction.orbit G t) μ := fun t μ _ ↦
    Kallenberg.Internal.Measure.nullMeasurableSet_range (measurable_smul_const t) μ
  have hconc : ∀ t : S, lam.orbitKernel g t (MulAction.orbit G t)ᶜ = 0 := by
    intro t
    have h0 : (lam.map (· • t)) (MulAction.orbit G t)ᶜ = 0 :=
      Kallenberg.Internal.Measure.map_compl_range_eq_zero (measurable_smul_const t)
        (hrange t _)
    rw [Measure.orbitKernel_apply lam hg, Measure.smul_apply, smul_eq_mul, h0, mul_zero]
  refine Kallenberg.Internal.Measure.mutuallySingular_of_disjoint (hrange s _) (hconc s)
    (hconc s') ?_
  rw [Set.disjoint_left]
  intro y hy hy'
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.1 hy
  obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.1 hy'
  exact h (MulAction.mem_orbit_iff.2 ⟨b⁻¹ * a, by rw [mul_smul, ha, ← hb, inv_smul_smul]⟩)

end Kallenberg

section SanityExamples

open MeasureTheory ProbabilityTheory

example : MeasurableSMul₂ ℤ (ℝ × ℝ) := inferInstance

example {G S : Type*} [Group G] [MeasurableSpace S] [MulAction G S] :
    MeasurableSet[MeasurableSpace.invariantsSMul G S] (Set.univ : Set S) := by
  exact MeasurableSet.univ

example {G S : Type*} [Group G] [MeasurableSpace S] [MulAction G S] :
    (0 : Measure S).IsErgodicOnInvariantSets G := by
  intro I _ _
  exact Or.inl rfl

example : (Measure.count : Measure PUnit).HasNormalizing PUnit := by
  refine ⟨fun _ ↦ 1, measurable_const, fun _ ↦ zero_lt_one, fun _ ↦ ?_⟩
  simp

example {G S : Type*} [Group G] [MeasurableSpace S] [MulAction G S]
    [MeasurableConstSMul G S] :
    Kernel.IsEquivariant G (Kernel.id : Kernel S S) := by
  intro r s
  simp only [Kernel.id_apply]
  exact (Measure.map_dirac' (measurable_const_smul r) s).symm

example : (Measure.count : Measure PUnit).modularHom 1 = 1 := by
  exact map_one _

example : Measure.addModularHom (Measure.count : Measure PUnit) (Multiplicative.ofAdd 0) = 1 := by
  exact map_one _

end SanityExamples
