/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
public import Kallenberg.Internal.PalmMeasures.StationaryShifts
public import Kallenberg.Internal.PalmMeasures.StationaryTranslations

/-! # Auxiliary results: The refined Campbell formula for stationary pairs

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.CampbellMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### Measurability of the integrals in the refined Campbell formula -/

section Generic

variable {E T : Type*} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
  [MeasurableNeg E] [Bornology E] [LocalizedSpace E] [MeasurableSpace T] [AddAction E T]
  [MeasurableVAdd₂ E T]

/-- The auxiliary function used to evaluate the integral defining the Palm measure after the
change of variables `x ↦ x - u`. -/
private noncomputable def windowLIntegral (B : Set E) (h : (Measure E × T) × E → ℝ≥0∞)
    (u : E) (z : Measure E × T) : ℝ≥0∞ :=
  ∫⁻ x, (B.indicator (1 : E → ℝ≥0∞)) (x - u) *
    h (boundedlyFinitePair z, x) ∂(evalKernelVersion (S := E) z.1)

omit [AddAction E T] [MeasurableVAdd₂ E T] in
private lemma measurable_windowLIntegral {B : Set E} (hB : MeasurableSet B)
    {h : (Measure E × T) × E → ℝ≥0∞} (hh : Measurable h) :
    Measurable (fun p : E × (Measure E × T) => windowLIntegral B h p.1 p.2) := by
  have hEvalFin : IsSFiniteKernel (evalKernelVersion (S := E)) :=
    isSFiniteKernel_evalKernelVersion
  let L : Kernel (E × (Measure E × T)) E :=
    (evalKernelVersion (S := E)).comap (fun q : E × (Measure E × T) => q.2.1)
      measurable_snd.fst
  have hLfin : IsSFiniteKernel L :=
    Kernel.IsSFiniteKernel.comap (κ := evalKernelVersion (S := E))
      (g := fun q : E × (Measure E × T) => q.2.1) measurable_snd.fst
  let G : (E × (Measure E × T)) × E → ℝ≥0∞ := fun q =>
    (B.indicator (1 : E → ℝ≥0∞)) (q.2 - q.1.1) *
      h (boundedlyFinitePair q.1.2, q.2)
  have hdiff : Measurable fun q : (E × (Measure E × T)) × E => q.2 - q.1.1 := by
    have hq2 : Measurable fun q : (E × (Measure E × T)) × E => q.2 := measurable_snd
    have hq11 : Measurable fun q : (E × (Measure E × T)) × E => q.1.1 := measurable_fst.fst
    have h := hq2.add hq11.neg
    convert h using 1
    funext q
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [sub_eq_add_neg]
  have hBind : Measurable fun q : (E × (Measure E × T)) × E =>
      (B.indicator (1 : E → ℝ≥0∞)) (q.2 - q.1.1) :=
    (measurable_const.indicator hB).comp hdiff
  have hPair : Measurable fun q : (E × (Measure E × T)) × E =>
      (boundedlyFinitePair q.1.2, q.2) :=
    (measurable_boundedlyFinitePair.comp measurable_fst.snd).prodMk measurable_snd
  have hG : Measurable G := hBind.mul (hh.comp hPair)
  have hInt := hG.lintegral_kernel_prod_right' (κ := L)
  convert hInt using 1
  funext q
  rfl

/-- The extension of `z ↦ ∫ h(θ_x z, x) dx` to all measures via the boundedly finite version. -/
private noncomputable def shiftLIntegral (lam : Measure E) (h : (Measure E × T) × E → ℝ≥0∞)
    (z : Measure E × T) : ℝ≥0∞ :=
  ∫⁻ x, h (Measure.vaddPair x (boundedlyFinitePair z), x) ∂lam

omit [MeasurableNeg E] in
private lemma measurable_shiftLIntegral {lam : Measure E} [SigmaFinite lam]
    {h : (Measure E × T) × E → ℝ≥0∞} (hh : Measurable h) :
    Measurable (shiftLIntegral lam h) := by
  let arg : (Measure E × T) × E → E × BoundedlyFiniteMeasure E × T :=
    fun q => (q.2, (q.1.1.boundedlyFiniteVersion, q.1.2))
  have hbf : Measurable (fun q : (Measure E × T) × E => q.1.1.boundedlyFiniteVersion) :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp measurable_fst.fst
  have harg : Measurable arg :=
    measurable_snd.prodMk (hbf.prodMk measurable_fst.snd)
  have hv : Measurable fun q : (Measure E × T) × E =>
      Measure.vaddPair q.2 (((q.1.1.boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E), q.1.2) := by
    have := measurable_vaddPair_boundedlyFinite.comp harg
    simpa only [Function.comp_def, arg] using this
  have hcomp : Measurable fun q : (Measure E × T) × E =>
      h (Measure.vaddPair q.2 (((q.1.1.boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E), q.1.2), q.2) :=
    hh.comp (hv.prodMk measurable_snd)
  have hInt := hcomp.lintegral_prod_right' (ν := lam)
  convert hInt using 1
  funext z
  rfl

end Generic

/-! ### The bounded-finite representation of `palmMeasureOn` -/

section GenericPalm

variable {Ω E T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
  [MeasurableNeg E] [Bornology E] [LocalizedSpace E] [MeasurableSpace T] [AddAction E T]
  [MeasurableVAdd₂ E T]
  {ξ : Ω → Measure E} {η : Ω → T}

private lemma palmMeasureOnMap_apply_not_isBoundedlyFinite (hborn : ∀ a : E,
    ∀ {B : Set E}, Bornology.IsBounded B → Bornology.IsBounded ((a + ·) '' B))
    (B : Set E) (p : BoundedlyFiniteMeasure E × T) :
    palmMeasureOnMap B p {z : Measure E × T | ¬ z.1.IsBoundedlyFinite} = 0 := by
  let Pset : Set (Measure E × T) := {z | ¬ z.1.IsBoundedlyFinite}
  have hPset : MeasurableSet Pset :=
    (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := E)).compl.preimage measurable_fst
  have hfy : Measurable (fun y : E => Measure.vaddPair (-y) ((p.1 : Measure E), p.2)) :=
      measurable_vaddPair_neg_of_isBoundedlyFinite p.1.2
  have hpre : (fun y : E => Measure.vaddPair (-y) ((p.1 : Measure E), p.2)) ⁻¹' Pset = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    simp only [Set.mem_preimage, Pset, Set.mem_ofPred_eq] at hy
    apply hy
    rw [Measure.vaddPair]
    simp only [vadd_eq_add]
    exact isBoundedlyFinite_map_add_left_of_isBounded_image p.1.2 hborn (-y)
  change ((p.1 : Measure E).restrict B).map
    (fun y : E => Measure.vaddPair (-y) ((p.1 : Measure E), p.2)) Pset = 0
  rw [Measure.map_apply hfy hPset, hpre]
  simp

/-- For a random measure and a measurable set, the first coordinate of a sample of
`palmMeasureOn` is almost surely boundedly finite. -/
theorem ae_isBoundedlyFinite_palmMeasureOn (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hborn : ∀ a : E, ∀ {B : Set E}, Bornology.IsBounded B → Bornology.IsBounded ((a + ·) '' B))
    {B : Set E} (hB : MeasurableSet B) :
    ∀ᵐ z ∂(palmMeasureOn B ξ η P), z.1.IsBoundedlyFinite := by
  rw [palmMeasureOn_eq_bind_palmMeasureOnMap hξ]
  let Pset : Set (Measure E × T) := {z | ¬ z.1.IsBoundedlyFinite}
  have hPset : MeasurableSet Pset :=
    (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := E)).compl.preimage measurable_fst
  have hg := aemeasurable_palmMeasureOnMap (T := T) hξ hη hB
  rw [ae_iff]
  change P.bind (fun ω => palmMeasureOnMap B ((ξ ω).boundedlyFiniteVersion, η ω)) Pset = 0
  rw [Measure.bind_apply hPset hg]
  have hzero : ∀ ω, palmMeasureOnMap B ((ξ ω).boundedlyFiniteVersion, η ω) Pset = 0 :=
    fun ω => palmMeasureOnMap_apply_not_isBoundedlyFinite hborn B _
  simp_rw [hzero]
  simp

/-- The integral formula computing `palmMeasureOn` as an expectation over the random measure. -/
private lemma lintegral_palmMeasureOn_eq {B : Set E} (hB : MeasurableSet B)
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    {F : Measure E × T → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂(palmMeasureOn B ξ η P)) =
      ∫⁻ ω, (∫⁻ y, F (Measure.vaddPair (-y) (ξ ω, η ω)) ∂((ξ ω).restrict B)) ∂P := by
  rw [palmMeasureOn_eq_bind_palmMeasureOnMap hξ]
  rw [Measure.lintegral_bind (aemeasurable_palmMeasureOnMap (T := T) hξ hη hB) hF.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  let μ : BoundedlyFiniteMeasure E := (ξ ω).boundedlyFiniteVersion
  have hfy : Measurable (fun y : E => Measure.vaddPair (-y) ((μ : Measure E), η ω)) :=
      measurable_vaddPair_neg_of_isBoundedlyFinite μ.2
  have hmap : (∫⁻ z, F z ∂(palmMeasureOnMap B (μ, η ω))) =
      ∫⁻ y, F (Measure.vaddPair (-y) ((μ : Measure E), η ω)) ∂((μ : Measure E).restrict B) := by
    change ∫⁻ z, F z ∂(((μ : Measure E).restrict B).map
      (fun y : E => Measure.vaddPair (-y) ((μ : Measure E), η ω))) = _
    rw [lintegral_map hF hfy]
  rw [hmap]
  have hμ : (μ : Measure E) = ξ ω :=
    Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
  rw [hμ]

/-- Any measurable shift-invariant event holding almost surely for `(ξ, η)` holds almost surely
for `palmMeasureOn`. -/
theorem ae_of_forall_ae_palmMeasureOn (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    {B : Set E} (hB : MeasurableSet B) {s : Set (Measure E × T)} (hs : MeasurableSet s)
    (hinv : ∀ (r : E) {z : Measure E × T}, z ∈ s → Measure.vaddPair r z ∈ s)
    (hp : ∀ᵐ ω ∂P, (ξ ω, η ω) ∈ s) :
    ∀ᵐ z ∂(palmMeasureOn B ξ η P), z ∈ s := by
  rw [ae_iff]
  change palmMeasureOn B ξ η P sᶜ = 0
  rw [palmMeasureOn_eq_bind_palmMeasureOnMap hξ]
  have hg := aemeasurable_palmMeasureOnMap (T := T) hξ hη hB
  rw [Measure.bind_apply hs.compl hg]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hξ.ae_isBoundedlyFinite, hp] with ω hbf hpω
  let μ : BoundedlyFiniteMeasure E := (ξ ω).boundedlyFiniteVersion
  have hμ : (μ : Measure E) = ξ ω :=
    Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbf
  have hfy : Measurable (fun y : E => Measure.vaddPair (-y) ((μ : Measure E), η ω)) :=
      measurable_vaddPair_neg_of_isBoundedlyFinite μ.2
  have hpre : (fun y : E => Measure.vaddPair (-y) ((μ : Measure E), η ω)) ⁻¹' sᶜ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    apply hy
    have hms : Measure.vaddPair (-y) (ξ ω, η ω) ∈ s := hinv (-y) hpω
    simpa only [hμ] using hms
  change (((μ : Measure E).restrict B).map
    (fun y : E => Measure.vaddPair (-y) ((μ : Measure E), η ω))) sᶜ = 0
  rw [Measure.map_apply hfy hs.compl, hpre]
  simp

end GenericPalm

/-! ### The main refined Campbell identity -/

section MainLemma

variable {Ω E T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
  [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
  [MeasurableNeg E] [Bornology E] [LocalizedSpace E] [MeasurableSpace T] [AddAction E T]
  [MeasurableVAdd₂ E T]
  {ξ : Ω → Measure E} {η : Ω → T}
  {lam : Measure E} [SigmaFinite lam] [lam.IsAddLeftInvariant] [lam.IsNegInvariant]

omit [Bornology E] [LocalizedSpace E] [SigmaFinite lam] in
private lemma lintegral_indicator_sub_eq {B : Set E} (hB : MeasurableSet B) (x : E) :
    ∫⁻ u, (B.indicator (1 : E → ℝ≥0∞)) (x - u) ∂lam = lam B := by
  have hneg : ∫⁻ u, (B.indicator (1 : E → ℝ≥0∞)) (x - u) ∂lam
      = ∫⁻ u, (B.indicator (1 : E → ℝ≥0∞)) (x + u) ∂lam := by
    have h := lintegral_neg_eq_self (μ := lam)
      (f := fun u : E => (B.indicator (1 : E → ℝ≥0∞)) (x + u))
    simpa only [sub_eq_add_neg] using h
  rw [hneg]
  rw [lintegral_add_left_eq_self (μ := lam) (f := B.indicator (1 : E → ℝ≥0∞)) x]
  rw [lintegral_indicator_one hB]

omit [MeasurableVAdd₂ E T] in
private lemma lintegral_restrict_eq_windowLIntegral_vaddPair
    (hborn : ∀ a : E, ∀ {B : Set E}, Bornology.IsBounded B → Bornology.IsBounded ((a + ·) '' B))
    {B : Set E} (hB : MeasurableSet B) {h : (Measure E × T) × E → ℝ≥0∞} (hh : Measurable h)
    (p : BoundedlyFiniteMeasure E × T) (u : E) :
    (∫⁻ y, h (Measure.vaddPair u ((p.1 : Measure E), p.2), u + y)
        ∂((p.1 : Measure E).restrict B)) =
      windowLIntegral B h u (Measure.vaddPair u ((p.1 : Measure E), p.2)) := by
  let μ : Measure E := (p.1 : Measure E)
  let t : T := p.2
  let z : Measure E × T := Measure.vaddPair u (μ, t)
  have hz_bf : z.1.IsBoundedlyFinite := by
    dsimp [z]
    rw [Measure.vaddPair]
    simp only [vadd_eq_add]
    exact isBoundedlyFinite_map_add_left_of_isBounded_image p.1.2 hborn u
  have hz_pair : boundedlyFinitePair z = z :=
      boundedlyFinitePair_eq_self hz_bf
  have hz_coe : evalKernelVersion (S := E) z.1 = z.1 :=
    evalKernelVersion_apply_of_isBoundedlyFinite hz_bf
  have hz_meas : z.1 = μ.map (fun x : E => u + x) := by
    dsimp [z]
    rw [Measure.vaddPair]
    simp only [vadd_eq_add]
  have hleft : (∫⁻ y, h (Measure.vaddPair u ((p.1 : Measure E), p.2), u + y)
        ∂((p.1 : Measure E).restrict B)) =
      ∫⁻ y, (B.indicator (1 : E → ℝ≥0∞)) y * h (z, u + y) ∂μ := by
    change ∫⁻ y in B, h (z, u + y) ∂μ = _
    rw [← lintegral_indicator hB (fun y : E => h (z, u + y))]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ B <;> simp [Set.indicator, hy]
  have hright : windowLIntegral B h u z =
      ∫⁻ x, (B.indicator (1 : E → ℝ≥0∞)) (x - u) * h (z, x) ∂z.1 := by
    simp only [windowLIntegral, hz_pair, hz_coe]
  have hmap : (∫⁻ x, (B.indicator (1 : E → ℝ≥0∞)) (x - u) * h (z, x) ∂z.1)
      = ∫⁻ y, (B.indicator (1 : E → ℝ≥0∞)) (u + y - u) * h (z, u + y) ∂μ := by
    rw [hz_meas]
    have htrans : Measurable (fun y : E => u + y) := MeasurableAdd.measurable_const_add u
    have hfm : Measurable (fun x : E => (B.indicator (1 : E → ℝ≥0∞)) (x - u) * h (z, x)) := by
      have hconst : Measurable (fun _ : E => u) := measurable_const
      have hsub : Measurable (fun x : E => x - u) := by
        have h := measurable_id.add hconst.neg
        convert h using 1
        funext x
        simp only [Pi.add_apply, Pi.neg_apply, id_eq]
        rw [sub_eq_add_neg]
      have hb : Measurable (fun x : E => (B.indicator (1 : E → ℝ≥0∞)) (x - u)) :=
        (measurable_const.indicator hB).comp hsub
      have hx : Measurable (fun x : E => h (z, x)) :=
        hh.comp (measurable_const.prodMk measurable_id)
      exact hb.mul hx
    rw [lintegral_map hfm htrans]
  rw [hleft, hright, hmap]
  apply lintegral_congr
  intro y
  have hy : u + y - u = y := by abel
  rw [hy]

omit [lam.IsNegInvariant] in
private lemma lintegral_palmMeasureOnMap_eq_windowLIntegral
    (hborn : ∀ a : E, ∀ {B : Set E}, Bornology.IsBounded B → Bornology.IsBounded ((a + ·) '' B))
    {B : Set E} (hB : MeasurableSet B) {h : (Measure E × T) × E → ℝ≥0∞} (hh : Measurable h)
    (p : BoundedlyFiniteMeasure E × T) :
    (∫⁻ z, shiftLIntegral lam h z ∂(palmMeasureOnMap B p)) =
      ∫⁻ u, windowLIntegral B h u (Measure.vaddPair u ((p.1 : Measure E), p.2)) ∂lam := by
  let μ : Measure E := (p.1 : Measure E)
  let t : T := p.2
  have hbfμ : μ.IsBoundedlyFinite := p.1.2
  have hSigmaμ : SigmaFinite μ := Measure.sigmaFinite_of_isBoundedlyFinite μ
  have hSFin : SFinite (μ.restrict B) := inferInstance
  have hfy : Measurable (fun y : E => Measure.vaddPair (-y) (μ, t)) :=
      measurable_vaddPair_neg_of_isBoundedlyFinite p.1.2
  calc
    ∫⁻ z, shiftLIntegral lam h z ∂(palmMeasureOnMap B p)
      = ∫⁻ y, shiftLIntegral lam h (Measure.vaddPair (-y) (μ, t)) ∂(μ.restrict B) := by
          change ∫⁻ z, shiftLIntegral lam h z ∂((μ.restrict B).map
            (fun y : E => Measure.vaddPair (-y) (μ, t))) = _
          rw [lintegral_map (measurable_shiftLIntegral hh) hfy]
    _ = ∫⁻ y, (∫⁻ x, h (Measure.vaddPair x (Measure.vaddPair (-y) (μ, t)), x) ∂lam)
          ∂(μ.restrict B) := by
          apply lintegral_congr
          intro y
          simp only [shiftLIntegral, boundedlyFinitePair]
          have hbf : (Measure.vaddPair (-y) (μ, t)).1.IsBoundedlyFinite := by
            dsimp [μ]
            rw [Measure.vaddPair]
            simp only [vadd_eq_add]
            exact isBoundedlyFinite_map_add_left_of_isBounded_image p.1.2 hborn (-y)
          rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbf]
    _ = ∫⁻ y, (∫⁻ x, h (Measure.vaddPair (x + -y) (μ, t), x) ∂lam)
          ∂(μ.restrict B) := by
          apply lintegral_congr
          intro y
          simp_rw [vaddPair_add]
    _ = ∫⁻ y, (∫⁻ u, h (Measure.vaddPair u (μ, t), u + y) ∂lam)
          ∂(μ.restrict B) := by
          apply lintegral_congr
          intro y
          have hshift := lintegral_add_right_eq_self (μ := lam)
            (f := fun u : E => h (Measure.vaddPair u (μ, t), u + y)) (-y)
          simpa [add_assoc] using hshift
    _ = ∫⁻ u, (∫⁻ y, h (Measure.vaddPair u (μ, t), u + y) ∂(μ.restrict B)) ∂lam := by
          apply lintegral_lintegral_swap
          have hv : Measurable fun q : E × E => Measure.vaddPair q.2 (μ, t) := by
            let qpair : E × E → E × BoundedlyFiniteMeasure E × T := fun q => (q.2, (p.1, p.2))
            have hq2 : Measurable fun q : E × E => q.2 := measurable_snd
            have hc1 : Measurable fun _ : E × E => p.1 := measurable_const
            have hc2 : Measurable fun _ : E × E => p.2 := measurable_const
            have hqpair : Measurable qpair := hq2.prodMk (hc1.prodMk hc2)
            have hcomp := measurable_vaddPair_boundedlyFinite.comp hqpair
            simpa only [Function.comp_def, qpair] using hcomp
          have hadd : Measurable fun q : E × E => q.2 + q.1 := by
            have hq2 : Measurable fun q : E × E => q.2 := measurable_snd
            have hq1 : Measurable fun q : E × E => q.1 := measurable_fst
            exact hq2.add hq1
          have hcomp : Measurable fun q : E × E =>
              h (Measure.vaddPair q.2 (μ, t), q.2 + q.1) :=
            hh.comp (hv.prodMk hadd)
          exact hcomp.aemeasurable
    _ = ∫⁻ u, windowLIntegral B h u (Measure.vaddPair u ((p.1 : Measure E), p.2)) ∂lam := by
          apply lintegral_congr
          intro u
          exact lintegral_restrict_eq_windowLIntegral_vaddPair hborn hB hh p u

omit [AddAction E T] [MeasurableVAdd₂ E T] in
private lemma lintegral_windowLIntegral_eq {B : Set E} (hB : MeasurableSet B)
    {h : (Measure E × T) × E → ℝ≥0∞} (hh : Measurable h) (z : Measure E × T) :
    (∫⁻ u, windowLIntegral B h u z ∂lam) =
      lam B * ∫⁻ x, h (boundedlyFinitePair z, x)
        ∂(((z.1).boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E) := by
  let μ : Measure E := ((z.1).boundedlyFiniteVersion : BoundedlyFiniteMeasure E)
  have hμbf : μ.IsBoundedlyFinite := (z.1.boundedlyFiniteVersion).2
  have hSigmaμ : SigmaFinite μ := Measure.sigmaFinite_of_isBoundedlyFinite μ
  have hSFinμ : SFinite μ := inferInstance
  have heval : evalKernelVersion (S := E) z.1 = μ := rfl
  have hswap : (∫⁻ u, windowLIntegral B h u z ∂lam) =
      ∫⁻ x, ∫⁻ u, (B.indicator (1 : E → ℝ≥0∞)) (x - u) * h (boundedlyFinitePair z, x) ∂lam ∂μ := by
    calc
      ∫⁻ u, windowLIntegral B h u z ∂lam
        = ∫⁻ u, ∫⁻ x, (B.indicator (1 : E → ℝ≥0∞)) (x - u) *
            h (boundedlyFinitePair z, x) ∂μ ∂lam := by
              apply lintegral_congr
              intro u
              simp only [windowLIntegral, heval]
      _ = ∫⁻ x, ∫⁻ u, (B.indicator (1 : E → ℝ≥0∞)) (x - u) *
            h (boundedlyFinitePair z, x) ∂lam ∂μ := by
              apply lintegral_lintegral_swap
              have hq2 : Measurable fun q : E × E => q.2 := measurable_snd
              have hq1 : Measurable fun q : E × E => q.1 := measurable_fst
              have hsub : Measurable fun q : E × E => q.2 - q.1 := by
                have h := hq2.add hq1.neg
                convert h using 1
                funext q
                simp only [Pi.add_apply, Pi.neg_apply]
                rw [sub_eq_add_neg]
              have hBind : Measurable fun q : E × E =>
                  (B.indicator (1 : E → ℝ≥0∞)) (q.2 - q.1) :=
                (measurable_const.indicator hB).comp hsub
              have hhx : Measurable fun q : E × E => h (boundedlyFinitePair z, q.2) := by
                have hpair : Measurable fun q : E × E => (boundedlyFinitePair z, q.2) :=
                  (measurable_const.prodMk measurable_snd)
                exact hh.comp hpair
              exact (hBind.mul hhx).aemeasurable
  rw [hswap]
  have hfactor : (∫⁻ x, ∫⁻ u, (B.indicator (1 : E → ℝ≥0∞)) (x - u) *
        h (boundedlyFinitePair z, x) ∂lam ∂μ) =
      ∫⁻ x, lam B * h (boundedlyFinitePair z, x) ∂μ := by
    apply lintegral_congr
    intro x
    have hsub : Measurable fun u : E => x - u := by
      have hconst : Measurable (fun _ : E => x) := measurable_const
      have h := hconst.add measurable_id.neg
      convert h using 1
      funext u
      simp only [Pi.add_apply, Pi.neg_apply, id_eq]
      rw [sub_eq_add_neg]
    have hind : Measurable fun u : E => (B.indicator (1 : E → ℝ≥0∞)) (x - u) :=
      (measurable_const.indicator hB).comp hsub
    have hmul := lintegral_mul_const (μ := lam) (h (boundedlyFinitePair z, x)) hind
    rw [hmul]
    rw [lintegral_indicator_sub_eq (lam := lam) hB x]
  rw [hfactor]
  have hhmeas : Measurable fun x : E => h (boundedlyFinitePair z, x) :=
    hh.comp (measurable_const.prodMk measurable_id)
  exact lintegral_const_mul (μ := μ) (lam B) hhmeas

/-- The refined Campbell identity for a general invariant measure `lam` and a measurable set `B`:
`∫ θ_x z dx d(palmMeasureOn B) = lam B · E ∫ h(ζ, x) ξ(dx)`. -/
theorem lintegral_palmMeasureOn_eq_mul
    (hborn : ∀ a : E, ∀ {B : Set E}, Bornology.IsBounded B → Bornology.IsBounded ((a + ·) '' B))
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair E ξ η P)
    {B : Set E} (hB : MeasurableSet B)
    {h : (Measure E × T) × E → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂lam ∂(palmMeasureOn B ξ η P)) =
      lam B * ∫⁻ ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P := by
  let ζ : Ω → Measure E × T := fun ω => (ξ ω, η ω)
  let ζv : Ω → Measure E × T := fun ω =>
    (((ξ ω).boundedlyFiniteVersion : Measure E), η ω)
  have hshift : Measurable (shiftLIntegral lam h) := measurable_shiftLIntegral hh
  have hζ : Measurable ζ := hξ.measurable.prodMk hη
  have hζv : Measurable ζv := by
    have h1 : Measurable (fun ω : Ω =>
        (((ξ ω).boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E)) :=
      measurable_subtype_coe.comp
        (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable)
    exact h1.prodMk hη
  have htop : (∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂lam ∂(palmMeasureOn B ξ η P)) =
      ∫⁻ z, shiftLIntegral lam h z ∂(palmMeasureOn B ξ η P) := by
    apply lintegral_congr_ae
    filter_upwards [ae_isBoundedlyFinite_palmMeasureOn (T := T) hξ hη hborn hB] with z hz
    simp only [shiftLIntegral, boundedlyFinitePair]
    rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hz]
  have hbind : (∫⁻ z, shiftLIntegral lam h z ∂(palmMeasureOn B ξ η P)) =
      ∫⁻ ω, (∫⁻ z, shiftLIntegral lam h z ∂(palmMeasureOnMap B ((ξ ω).boundedlyFiniteVersion, η ω))) ∂P := by
    rw [palmMeasureOn_eq_bind_palmMeasureOnMap hξ]
    rw [Measure.lintegral_bind (aemeasurable_palmMeasureOnMap (T := T) hξ hη hB)
      hshift.aemeasurable]
  have hkey : (∫⁻ ω, (∫⁻ z, shiftLIntegral lam h z ∂(palmMeasureOnMap B ((ξ ω).boundedlyFiniteVersion, η ω))) ∂P) =
      ∫⁻ ω, (∫⁻ u, windowLIntegral B h u (Measure.vaddPair u (((ξ ω).boundedlyFiniteVersion : Measure E), η ω)) ∂lam) ∂P := by
    apply lintegral_congr
    intro ω
    exact lintegral_palmMeasureOnMap_eq_windowLIntegral hborn hB hh
      (((ξ ω).boundedlyFiniteVersion : BoundedlyFiniteMeasure E), η ω)
  have hswap1 : (∫⁻ ω, (∫⁻ u, windowLIntegral B h u (Measure.vaddPair u (ζv ω)) ∂lam) ∂P) =
      ∫⁻ u, (∫⁻ ω, windowLIntegral B h u (Measure.vaddPair u (ζv ω)) ∂P) ∂lam := by
    apply lintegral_lintegral_swap
    have hpair : Measurable fun q : Ω × E =>
        (q.2, (((ξ q.1).boundedlyFiniteVersion : BoundedlyFiniteMeasure E), η q.1)) := by
      have hq2 : Measurable fun q : Ω × E => q.2 := measurable_snd
      have hbf : Measurable fun q : Ω × E => (ξ q.1).boundedlyFiniteVersion :=
        Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp
          (hξ.measurable.comp measurable_fst)
      have hηq : Measurable fun q : Ω × E => η q.1 := hη.comp measurable_fst
      exact hq2.prodMk (hbf.prodMk hηq)
    have hv : Measurable fun q : Ω × E => Measure.vaddPair q.2 (ζv q.1) := by
      have := measurable_vaddPair_boundedlyFinite.comp hpair
      simpa only [Function.comp_def, ζv] using this
    have harg : Measurable fun q : Ω × E => (q.2, Measure.vaddPair q.2 (ζv q.1)) :=
      measurable_snd.prodMk hv
    exact ((measurable_windowLIntegral hB hh).comp harg).aemeasurable
  have hstat_ae (u : E) :
      (∫⁻ ω, windowLIntegral B h u (Measure.vaddPair u (ζv ω)) ∂P) =
      ∫⁻ ω, windowLIntegral B h u (Measure.vaddPair u (ζ ω)) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    rw [show ζv ω = (((ξ ω).boundedlyFiniteVersion : Measure E), η ω) from rfl]
    rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω]
  have hstat (u : E) :
      (∫⁻ ω, windowLIntegral B h u (Measure.vaddPair u (ζ ω)) ∂P) =
      ∫⁻ ω, windowLIntegral B h u (ζ ω) ∂P := by
    have hcu : Measurable (fun _ : Measure E × T => u) := measurable_const
    have hu_meas : Measurable fun z : Measure E × T => windowLIntegral B h u z := by
      have := (measurable_windowLIntegral hB hh).comp (hcu.prodMk measurable_id)
      simpa only [Function.comp_def, id_eq] using this
    calc
      (∫⁻ ω, windowLIntegral B h u (Measure.vaddPair u (ζ ω)) ∂P)
        = ∫⁻ z, windowLIntegral B h u z ∂(P.map fun ω => Measure.vaddPair u (ζ ω)) :=
            (lintegral_map' hu_meas.aemeasurable (hst u).aemeasurable_fst).symm
      _ = ∫⁻ z, windowLIntegral B h u z ∂(P.map ζ) := by rw [(hst u).map_eq]
      _ = ∫⁻ ω, windowLIntegral B h u (ζ ω) ∂P :=
            lintegral_map' hu_meas.aemeasurable hζ.aemeasurable
  have hstat_all : (∫⁻ u, (∫⁻ ω, windowLIntegral B h u (Measure.vaddPair u (ζv ω)) ∂P) ∂lam) =
      ∫⁻ u, (∫⁻ ω, windowLIntegral B h u (ζ ω) ∂P) ∂lam := by
    apply lintegral_congr
    intro u
    rw [hstat_ae u, hstat u]
  have hswap2 : (∫⁻ u, (∫⁻ ω, windowLIntegral B h u (ζ ω) ∂P) ∂lam) =
      ∫⁻ ω, (∫⁻ u, windowLIntegral B h u (ζ ω) ∂lam) ∂P := by
    apply lintegral_lintegral_swap
    have hpair : Measurable fun q : E × Ω => (q.1, ζ q.2) :=
      measurable_fst.prodMk (hζ.comp measurable_snd)
    have hcomp := (measurable_windowLIntegral hB hh).comp hpair
    change AEMeasurable (fun q : E × Ω => windowLIntegral B h q.1 (ζ q.2)) (lam.prod P)
    exact hcomp.aemeasurable
  have hphi : (∫⁻ ω, (∫⁻ u, windowLIntegral B h u (ζ ω) ∂lam) ∂P) =
      ∫⁻ ω, lam B * ∫⁻ x, h (boundedlyFinitePair (ζ ω), x)
        ∂(((ξ ω).boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E) ∂P := by
    apply lintegral_congr
    intro ω
    exact lintegral_windowLIntegral_eq hB hh (ζ ω)
  have hbf_ae : (fun ω => lam B * ∫⁻ x, h (boundedlyFinitePair (ζ ω), x)
        ∂(((ξ ω).boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E)) =ᵐ[P]
      fun ω => lam B * ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    simp only [ζ, boundedlyFinitePair]
    rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω]
  have hconst : (∫⁻ ω, lam B * ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P) =
      lam B * ∫⁻ ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P := by
    have hF : Measurable fun p : Ω × E => h ((ξ p.1, η p.1), p.2) := by
      have hpair : Measurable fun p : Ω × E => ((ξ p.1, η p.1), p.2) :=
        (hζ.comp measurable_fst).prodMk measurable_snd
      exact hh.comp hpair
    have hI : AEMeasurable (fun ω => ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω)) P :=
      aemeasurable_lintegral hξ hF
    exact lintegral_const_mul'' (μ := P) (lam B) hI
  have hphi_ae : (∫⁻ ω, lam B * ∫⁻ x, h (boundedlyFinitePair (ζ ω), x)
        ∂(((ξ ω).boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E) ∂P) =
      ∫⁻ ω, lam B * ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P := by
    exact lintegral_congr_ae hbf_ae
  exact htop.trans (hbind.trans (hkey.trans (hswap1.trans (hstat_all.trans (hswap2.trans
    (hphi.trans (hphi_ae.trans hconst)))))))

end MainLemma

/-! ### Euclidean-space properties and the four statements -/

section Euclidean

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {d : ℕ} [MeasurableSpace T] [AddAction (EuclideanSpace ℝ (Fin d)) T]
  [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- Check of `palmMeasure`, [kallenberg2021], proof of Theorem 31.3 (i): the refined Campbell
formula for a stationary pair `ζ = (ξ, η)`: `E^ξ ∫ h(θ_x ζ, x) dx = E ∫ h(ζ, x) ξ(dx)`. -/
theorem lintegral_palmMeasure_vaddPair [SFinite P] (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {h : (Measure (EuclideanSpace ℝ (Fin d)) × T) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume ∂(palmMeasure ξ η P) = ∫⁻ ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P := by
  let E := EuclideanSpace ℝ (Fin d)
  let c : Set E := Kallenberg.euclideanCube (d := d) 1
  have hc : MeasurableSet c := by
    simpa only [c, Kallenberg.euclideanCube] using
      (Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1)
  have hvol : (volume : Measure E) c = 1 := volume_euclideanCube_one d
  have hborn : ∀ a : E, ∀ {B : Set E}, Bornology.IsBounded B → Bornology.IsBounded ((a + ·) '' B) :=
    fun a _ hB => isBounded_image_add_left a hB
  have hmain := lintegral_palmMeasureOn_eq_mul (lam := (volume : Measure E)) hborn hξ hη hst hc hh
  change (∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂(volume : Measure E) ∂(palmMeasureOn c ξ η P)) = _
  rw [hmain, hvol, one_mul]

/-- Check of `palmMeasureOn`, [kallenberg2021], Theorem 31.2 (ii): for a stationary pair the unit
cube can be replaced by any measurable set, up to the factor `λ^d B`. -/
theorem palmMeasureOn_eq_smul_palmMeasure [SFinite P] (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    palmMeasureOn B ξ η P = volume B • palmMeasure ξ η P := by
  let E := EuclideanSpace ℝ (Fin d)
  let c : Set E := Kallenberg.euclideanCube (d := d) 1
  have hc : MeasurableSet c := by
    simpa only [c, Kallenberg.euclideanCube] using
      (Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1)
  have hvol : (volume : Measure E) c = 1 := volume_euclideanCube_one d
  have hborn : ∀ a : E, ∀ {B : Set E}, Bornology.IsBounded B → Bornology.IsBounded ((a + ·) '' B) :=
    fun a _ hB => isBounded_image_add_left a hB
  apply (Measure.ext_iff_lintegral _).2
  intro f hf
  let hfun : (Measure E × T) × E → ℝ≥0∞ := fun p =>
    f (Measure.vaddPair (-p.2) (boundedlyFinitePair p.1)) * (c.indicator (1 : E → ℝ≥0∞)) p.2
  have hfun_meas : Measurable hfun := by
    have h1 : Measurable fun p : (Measure E × T) × E =>
        f (Measure.vaddPair (-p.2) (boundedlyFinitePair p.1)) :=
      hf.comp (measurable_vaddPair_boundedlyFinitePair.comp (measurable_snd.neg.prodMk measurable_fst))
    have h2 : Measurable fun p : (Measure E × T) × E =>
        (c.indicator (1 : E → ℝ≥0∞)) p.2 :=
      (measurable_const.indicator hc).comp measurable_snd
    exact h1.mul h2
  have hmain := lintegral_palmMeasureOn_eq_mul (lam := (volume : Measure E)) hborn hξ hη hst hB hfun_meas
  have hL : (∫⁻ z, ∫⁻ x, hfun (Measure.vaddPair x z, x) ∂(volume : Measure E)
        ∂(palmMeasureOn B ξ η P)) =
      ∫⁻ z, f z ∂(palmMeasureOn B ξ η P) := by
    apply lintegral_congr_ae
    filter_upwards [ae_isBoundedlyFinite_palmMeasureOn (T := T) hξ hη hborn hB] with z hz
    have hinner : (∫⁻ x, hfun (Measure.vaddPair x z, x) ∂(volume : Measure E)) = f z := by
      have h_point : ∀ x : E, hfun (Measure.vaddPair x z, x) =
          f z * (c.indicator (1 : E → ℝ≥0∞)) x := by
        intro x
        simp only [hfun]
        have hbf : (Measure.vaddPair x z).1.IsBoundedlyFinite := by
          rw [Measure.vaddPair]
          simp only [vadd_eq_add]
          exact isBoundedlyFinite_map_add_left_of_isBounded_image hz hborn x
        have hbfpair : boundedlyFinitePair (Measure.vaddPair x z) = Measure.vaddPair x z :=
      boundedlyFinitePair_eq_self hbf
        rw [hbfpair, vaddPair_neg x z]
      calc
        ∫⁻ x, hfun (Measure.vaddPair x z, x) ∂(volume : Measure E)
          = ∫⁻ x, f z * (c.indicator (1 : E → ℝ≥0∞)) x ∂(volume : Measure E) := by
              apply lintegral_congr
              intro x
              exact h_point x
        _ = f z * ∫⁻ x, (c.indicator (1 : E → ℝ≥0∞)) x ∂(volume : Measure E) :=
              lintegral_const_mul (μ := (volume : Measure E)) (f z)
                (measurable_const.indicator hc)
        _ = f z := by rw [lintegral_indicator_one hc, hvol, mul_one]
    rw [hinner]
  have hR : (∫⁻ ω, ∫⁻ x, hfun ((ξ ω, η ω), x) ∂(ξ ω) ∂P) =
      ∫⁻ z, f z ∂(palmMeasure ξ η P) := by
    rw [show palmMeasure ξ η P = palmMeasureOn c ξ η P from rfl]
    rw [lintegral_palmMeasureOn_eq hc hξ hη hf]
    apply lintegral_congr_ae
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    have hpair : boundedlyFinitePair (ξ ω, η ω) = (ξ ω, η ω) :=
      boundedlyFinitePair_eq_self hω
    have hfun_eq : ∀ x : E, hfun ((ξ ω, η ω), x) =
        f (Measure.vaddPair (-x) (ξ ω, η ω)) * (c.indicator (1 : E → ℝ≥0∞)) x := by
      intro x
      simp only [hfun, hpair]
    rw [show (∫⁻ x, hfun ((ξ ω, η ω), x) ∂(ξ ω)) =
        ∫⁻ x, f (Measure.vaddPair (-x) (ξ ω, η ω)) * (c.indicator (1 : E → ℝ≥0∞)) x ∂(ξ ω) by
      apply lintegral_congr; intro x; exact hfun_eq x]
    have hprod : (fun x : E => f (Measure.vaddPair (-x) (ξ ω, η ω)) *
          (c.indicator (1 : E → ℝ≥0∞)) x) =
        c.indicator (fun x : E => f (Measure.vaddPair (-x) (ξ ω, η ω))) := by
      funext x
      by_cases hx : x ∈ c <;> simp [Set.indicator, hx]
    rw [hprod, lintegral_indicator hc]
  change (∫⁻ z, f z ∂(palmMeasureOn B ξ η P)) =
    ∫⁻ z, f z ∂(volume B • palmMeasure ξ η P)
  rw [lintegral_smul_measure]
  simp only [smul_eq_mul]
  calc
    (∫⁻ z, f z ∂(palmMeasureOn B ξ η P))
      = ∫⁻ z, ∫⁻ x, hfun (Measure.vaddPair x z, x) ∂(volume : Measure E)
          ∂(palmMeasureOn B ξ η P) := hL.symm
    _ = volume B * ∫⁻ ω, ∫⁻ x, hfun ((ξ ω, η ω), x) ∂(ξ ω) ∂P := hmain
    _ = volume B * ∫⁻ z, f z ∂(palmMeasure ξ η P) := by rw [hR]

/-- Check of `palmMeasure`, [kallenberg2021], before Theorem 31.2: for a stationary pair, the
measure at `0` of an invariant Palm kernel of `η`, for the supporting measure `λ^d`, is the image of
the joint Palm measure under `(μ, t) ↦ t`. -/
theorem palmKernel_apply_zero_eq_map_palmMeasure [SFinite P] (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) [StandardBorelSpace T] {κ : Kernel (EuclideanSpace ℝ (Fin d)) T}
    (hκ : IsPalmKernel κ volume ξ η P) (hinv : ∀ r s, κ (r + s) = (κ s).map (r +ᵥ ·)) :
    κ 0 = (palmMeasure ξ η P).map Prod.snd := by
  let E := EuclideanSpace ℝ (Fin d)
  let c : Set E := Kallenberg.euclideanCube (d := d) 1
  have hc : MeasurableSet c := by
    simpa only [c, Kallenberg.euclideanCube] using
      (Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1)
  have hvol : (volume : Measure E) c = 1 := volume_euclideanCube_one d
  apply (Measure.ext_iff_lintegral _).2
  intro f hf
  let hfun : (Measure E × T) × E → ℝ≥0∞ := fun p =>
    f (-p.2 +ᵥ p.1.2) * (c.indicator (1 : E → ℝ≥0∞)) p.2
  have hfun_meas : Measurable hfun := by
    have hneg : Measurable fun p : (Measure E × T) × E => -p.2 := measurable_snd.neg
    have hmark : Measurable fun p : (Measure E × T) × E => p.1.2 := measurable_fst.snd
    have hv : Measurable fun p : (Measure E × T) × E => -p.2 +ᵥ p.1.2 :=
      measurable_vadd.comp (hneg.prodMk hmark)
    have h1 : Measurable fun p : (Measure E × T) × E => f (-p.2 +ᵥ p.1.2) := hf.comp hv
    have h2 : Measurable fun p : (Measure E × T) × E =>
        (c.indicator (1 : E → ℝ≥0∞)) p.2 :=
      (measurable_const.indicator hc).comp measurable_snd
    exact h1.mul h2
  have hmain := lintegral_palmMeasure_vaddPair (d := d) hξ hη hst hfun_meas
  have hL : (∫⁻ z, ∫⁻ x, hfun (Measure.vaddPair x z, x) ∂volume ∂(palmMeasure ξ η P)) =
      ∫⁻ z, f z.2 ∂(palmMeasure ξ η P) := by
    apply lintegral_congr
    intro z
    have hpoint : ∀ x : E, hfun (Measure.vaddPair x z, x) =
        f z.2 * (c.indicator (1 : E → ℝ≥0∞)) x := by
      intro x
      simp only [hfun]
      rw [show -x +ᵥ (Measure.vaddPair x z).2 = z.2 from by
        rw [Measure.vaddPair]
        simp]
    calc
      ∫⁻ x, hfun (Measure.vaddPair x z, x) ∂volume
        = ∫⁻ x, f z.2 * (c.indicator (1 : E → ℝ≥0∞)) x ∂volume := by
            apply lintegral_congr; intro x; exact hpoint x
      _ = f z.2 * ∫⁻ x, (c.indicator (1 : E → ℝ≥0∞)) x ∂volume :=
            lintegral_const_mul (μ := (volume : Measure E)) (f z.2)
              (measurable_const.indicator hc)
      _ = f z.2 := by rw [lintegral_indicator_one hc, hvol, mul_one]
  have hR : (∫⁻ ω, ∫⁻ x, hfun ((ξ ω, η ω), x) ∂(ξ ω) ∂P) =
      ∫⁻ z, f z ∂(κ 0) := by
    let g : E × T → ℝ≥0∞ := fun p =>
      (c.indicator (1 : E → ℝ≥0∞)) p.1 * f (-p.1 +ᵥ p.2)
    have hg_meas : Measurable g := by
      have hnege : Measurable fun q : E × T => -q.1 := measurable_fst.neg
      have hv : Measurable fun q : E × T => -q.1 +ᵥ q.2 :=
        measurable_vadd.comp (hnege.prodMk measurable_snd)
      have h1 : Measurable fun q : E × T => f (-q.1 +ᵥ q.2) := hf.comp hv
      have h2 : Measurable fun q : E × T => (c.indicator (1 : E → ℝ≥0∞)) q.1 :=
        (measurable_const.indicator hc).comp measurable_fst
      exact h2.mul h1
    have hcamp := lintegral_campbellMeasure (S := E) (T := T) hξ hη hg_meas
    have hR1 : (∫⁻ ω, ∫⁻ x, hfun ((ξ ω, η ω), x) ∂(ξ ω) ∂P) =
        ∫⁻ q, g q ∂(campbellMeasure ξ η P) := by
      rw [hcamp]
      apply lintegral_congr
      intro ω
      apply lintegral_congr
      intro x
      simp only [hfun, g]
      rw [mul_comm]
    have hκfin : IsSFiniteKernel κ := hκ.isSFiniteKernel
    have hcomp : (∫⁻ q, g q ∂(campbellMeasure ξ η P)) =
        ∫⁻ s, ∫⁻ t, (c.indicator (1 : E → ℝ≥0∞)) s * f (-s +ᵥ t) ∂κ s ∂volume := by
      rw [hκ.campbellMeasure_eq]
      exact Measure.lintegral_compProd (μ := (volume : Measure E)) (κ := κ) hg_meas
    have hinner : (∫⁻ s, ∫⁻ t, (c.indicator (1 : E → ℝ≥0∞)) s * f (-s +ᵥ t) ∂κ s ∂volume) =
        ∫⁻ s, (c.indicator (1 : E → ℝ≥0∞)) s * (∫⁻ t, f t ∂κ 0) ∂volume := by
      apply lintegral_congr
      intro s
      have htrans : Measurable (fun t : T => -s +ᵥ t) :=
        measurable_vadd.comp (measurable_const.prodMk measurable_id)
      have hκmap : κ 0 = (κ s).map (fun t : T => -s +ᵥ t) := by
        have := hinv (-s) s
        simpa only [neg_add_cancel] using this
      calc
        ∫⁻ t, (c.indicator (1 : E → ℝ≥0∞)) s * f (-s +ᵥ t) ∂κ s
          = (c.indicator (1 : E → ℝ≥0∞)) s * ∫⁻ t, f (-s +ᵥ t) ∂κ s :=
              lintegral_const_mul (μ := κ s) ((c.indicator (1 : E → ℝ≥0∞)) s) (hf.comp htrans)
        _ = (c.indicator (1 : E → ℝ≥0∞)) s * ∫⁻ t, f t ∂κ 0 := by
              congr 1
              rw [hκmap]
              exact (lintegral_map hf htrans).symm
    rw [hR1, hcomp, hinner]
    have hind : Measurable fun s : E => (c.indicator (1 : E → ℝ≥0∞)) s :=
      measurable_const.indicator hc
    rw [lintegral_mul_const (μ := (volume : Measure E)) (∫⁻ t, f t ∂κ 0) hind]
    rw [lintegral_indicator_one hc, hvol, one_mul]
  calc
    (∫⁻ t, f t ∂(κ 0))
      = ∫⁻ ω, ∫⁻ x, hfun ((ξ ω, η ω), x) ∂(ξ ω) ∂P := hR.symm
    _ = (∫⁻ z, ∫⁻ x, hfun (Measure.vaddPair x z, x) ∂volume ∂(palmMeasure ξ η P)) := hmain.symm
    _ = ∫⁻ z, f z.2 ∂(palmMeasure ξ η P) := hL
    _ = ∫⁻ t, f t ∂((palmMeasure ξ η P).map Prod.snd) := by
          rw [lintegral_map hf measurable_snd]

/-- The mass of the Palm measure `palmMeasure ξ η P` is the intensity `E ξ [0, 1)^d` of the unit
cube. The pair `(ξ, η)` need not be stationary. -/
theorem palmMeasure_apply_univ_eq_bind_cube
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) :
    palmMeasure ξ η P Set.univ = P.bind ξ (Kallenberg.euclideanCube (d := d) 1) := by
  let c : Set (EuclideanSpace ℝ (Fin d)) := Kallenberg.euclideanCube (d := d) 1
  have hc : MeasurableSet c := Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1
  have h1 : palmMeasure ξ η P Set.univ = ∫⁻ z, (1 : ℝ≥0∞) ∂(palmMeasure ξ η P) :=
    lintegral_one.symm
  rw [h1]
  change ∫⁻ z, (1 : ℝ≥0∞) ∂(palmMeasureOn c ξ η P) = _
  rw [lintegral_palmMeasureOn_eq hc hξ hη measurable_const]
  simp_rw [lintegral_one, Measure.restrict_apply_univ]
  exact (Measure.bind_apply hc hξ.measurable.aemeasurable).symm

/-- Check of `palmDistribution`, [kallenberg2021], before Theorem 31.5: it is a probability measure
when the intensity of the unit cube is finite and not `0`. -/
theorem isProbabilityMeasure_palmDistribution (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (h0 : P.bind ξ (euclideanCube 1) ≠ 0) (hfin : P.bind ξ (euclideanCube 1) ≠ ∞) : IsProbabilityMeasure (palmDistribution ξ η P) := by
  rw [isProbabilityMeasure_iff]
  unfold palmDistribution
  rw [Measure.smul_apply]
  simp only [smul_eq_mul]
  rw [palmMeasure_apply_univ_eq_bind_cube hξ hη]
  exact ENNReal.inv_mul_cancel h0 hfin

end Euclidean

/-! ### The real-line form of the refined Campbell identity -/

section RealLine

/-- The refined Campbell identity on `ℝ` with the set `[0, 1)` and Lebesgue measure. -/
theorem lintegral_palmMeasure_vaddPair_real
    {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
    [MeasurableSpace T] [AddAction ℝ T] [MeasurableVAdd₂ ℝ T]
    {ξ : Ω → Measure ℝ} {η : Ω → T}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair ℝ ξ η P)
    {h : (Measure ℝ × T) × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume ∂(palmMeasureOn (Set.Ico 0 1) ξ η P) =
      ∫⁻ ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P := by
  have hB : MeasurableSet (Set.Ico (0 : ℝ) 1) := measurableSet_Ico
  have hborn : ∀ a : ℝ, ∀ {B : Set ℝ}, Bornology.IsBounded B → Bornology.IsBounded ((a + ·) '' B) :=
    fun a _ hB => isBounded_image_add_left a hB
  have hvol : volume (Set.Ico (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Ico]
    simp
  have hmain := lintegral_palmMeasureOn_eq_mul (lam := (volume : Measure ℝ)) hborn hξ hη hst hB hh
  rw [hmain, hvol, one_mul]

end RealLine

end Kallenberg.Internal.PalmMeasures
