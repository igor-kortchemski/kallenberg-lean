/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.ShiftTailFields
public import Kallenberg.Internal.ErgodicTheory.ProductSamplingLaws

/-! # Auxiliary results: Exactly invariant sets of paths do not suffice in continuous time

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InvariantSampling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.ErgodicTheory

/-- For every countable set of reals there is a real shift `h` such that `d + h ∉ D` for all
`d ∈ D`. -/
private lemma exists_add_notMem_of_countable_real (D : Set ℝ) (hD : D.Countable) :
    ∃ h : ℝ, ∀ d ∈ D, d + h ∉ D := by
  let Bad : Set ℝ := {x | ∃ d ∈ D, d + x ∈ D}
  have hBad : Bad.Countable := by
    have himg : Bad ⊆ (fun p : ℝ × ℝ => p.2 - p.1) '' (D ×ˢ D) := by
      rintro x ⟨d, hd, hdx⟩
      refine ⟨(d, d + x), ⟨hd, hdx⟩, ?_⟩
      simp
    exact (hD.prod hD).image _ |>.mono himg
  have hsub : ¬ (Set.univ : Set ℝ) ⊆ Bad := fun hsub =>
    (Set.not_countable_univ (α := ℝ)) (hBad.mono hsub)
  obtain ⟨h, -, hh⟩ := Set.not_subset.1 hsub
  refine ⟨h, fun d hd hmem => hh ?_⟩
  exact ⟨d, hd, hmem⟩

/-- The exactly invariant σ-field on the space of all real-valued paths with times in `ℝ` is
trivial. -/
private lemma jointInvariants_shiftPath_real_eq_bot :
    MeasurableSpace.jointInvariants (fun t : ℝ ↦ shiftPath (S := ℝ) t) = ⊥ :=
  jointInvariants_shiftPath_eq_bot_of_forall_countable fun _ hD =>
    exists_add_notMem_of_countable_real _ hD

/-- The bounded continuous test function `x ↦ min 1 |x 0 - x 1|` on `ℕ → ℝ`, used to separate
constant paths from independent coordinates. -/
private noncomputable def samplingPathTestFunction : (ℕ → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℕ → ℝ => min (1 : ℝ) |x 0 - x 1|, by fun_prop⟩
    1 (by
      intro x y
      change dist (min (1 : ℝ) |x 0 - x 1|) (min (1 : ℝ) |y 0 - y 1|) ≤ 1
      rw [Real.dist_eq, abs_le]
      have hx0 : 0 ≤ min (1 : ℝ) |x 0 - x 1| := le_min zero_le_one (abs_nonneg _)
      have hx1 : min (1 : ℝ) |x 0 - x 1| ≤ 1 := min_le_left _ _
      have hy0 : 0 ≤ min (1 : ℝ) |y 0 - y 1| := le_min zero_le_one (abs_nonneg _)
      have hy1 : min (1 : ℝ) |y 0 - y 1| ≤ 1 := min_le_left _ _
      constructor <;> linarith)

/-- The real mass of a two-coordinate box under an infinite product measure whose factors all
have mass `2⁻¹` at `a` and at `b`. -/
private lemma measureReal_box_two {ν : Measure ℝ} [IsProbabilityMeasure ν] (a b : ℝ)
    (ha : ν {a} = (2⁻¹ : ℝ≥0∞)) (hb : ν {b} = (2⁻¹ : ℝ≥0∞)) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real {x : ℕ → ℝ | x 0 = a ∧ x 1 = b} = 1 / 4 := by
  have hbox : {x : ℕ → ℝ | x 0 = a ∧ x 1 = b} =
      Set.pi ({0, 1} : Finset ℕ) (fun i => if i = 0 then ({a} : Set ℝ) else {b}) := by
    ext x
    simp
  have hm : Measure.infinitePi (fun _ : ℕ ↦ ν) {x : ℕ → ℝ | x 0 = a ∧ x 1 = b} =
      (2⁻¹ : ℝ≥0∞) * 2⁻¹ := by
    rw [hbox, Measure.infinitePi_pi]
    · simp [ha, hb]
    · intro i hi
      split_ifs <;> measurability
  rw [Measure.real, hm, ENNReal.toReal_mul]
  norm_num

/-- The integral of `min 1 |x 0 - x 1|` against an infinite product of a probability measure with
atom masses `2⁻¹` at `0` and at `1` is `1 / 2`. -/
private lemma integral_min_abs_infinitePi_eq_half {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h0 : ν {0} = (2⁻¹ : ℝ≥0∞)) (h1 : ν {1} = (2⁻¹ : ℝ≥0∞)) :
    ∫ x, min (1 : ℝ) |x 0 - x 1| ∂(Measure.infinitePi fun _ : ℕ ↦ ν) = 1 / 2 := by
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let F : (ℕ → ℝ) → ℝ := fun x => min (1 : ℝ) |x 0 - x 1|
  let S : Set (ℕ → ℝ) := Set.univ.pi fun _ : ℕ ↦ ({0, 1} : Set ℝ)
  let A01 : Set (ℕ → ℝ) := {x | x 0 = 0 ∧ x 1 = 1}
  let A10 : Set (ℕ → ℝ) := {x | x 0 = 1 ∧ x 1 = 0}
  have hS : MeasurableSet S := by
    exact MeasurableSet.pi Set.countable_univ fun _ _ => by measurability
  have h01 : ν ({0, 1} : Set ℝ) = 1 := by
    have hdisj : Disjoint ({0} : Set ℝ) {1} := by simp
    rw [show ({0, 1} : Set ℝ) = ({0} : Set ℝ) ∪ {1} from rfl,
      measure_union hdisj (measurableSet_singleton 1), h0, h1]
    exact ENNReal.inv_two_add_inv_two
  have hS_mass : μ S = 1 := by
    have h := Measure.infinitePi_pi_univ (μ := fun _ : ℕ ↦ ν)
      (t := fun _ : ℕ ↦ ({0, 1} : Set ℝ)) (by intro _; measurability)
    rw [show μ S = Measure.infinitePi (fun _ : ℕ ↦ ν) S from rfl,
      show S = Set.univ.pi (fun _ : ℕ ↦ ({0, 1} : Set ℝ)) from rfl, h]
    simp [h01]
  have hScompl : μ Sᶜ = 0 := by
    have hfin : μ S ≠ ∞ := by rw [hS_mass]; exact ENNReal.one_ne_top
    rw [measure_compl hS hfin, hS_mass]
    simp
  have hA01 : MeasurableSet A01 := by measurability
  have hA10 : MeasurableSet A10 := by measurability
  have hAunion : MeasurableSet (A01 ∪ A10) := hA01.union hA10
  have hF_eq : ∀ x, x ∈ S → F x = (A01 ∪ A10).indicator (fun _ => (1 : ℝ)) x := by
    intro x hx
    have hx0mem : x 0 ∈ ({0, 1} : Set ℝ) := hx 0 (Set.mem_univ 0)
    have hx1mem : x 1 ∈ ({0, 1} : Set ℝ) := hx 1 (Set.mem_univ 1)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0mem hx1mem
    rcases hx0mem with hx0 | hx0 <;> rcases hx1mem with hx1 | hx1 <;>
      simp [F, A01, A10, hx0, hx1]
  have hae : F =ᵐ[μ] (A01 ∪ A10).indicator (fun _ => (1 : ℝ)) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ hScompl
    intro x hx
    by_contra hxS
    have hxS' : x ∈ S := by simpa using hxS
    exact hx (hF_eq x hxS')
  have hdisj : Disjoint A01 A10 := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp [A01, A10] at hx1 hx2
    linarith
  have hA01_real : μ.real A01 = 1 / 4 := by
    simpa [μ, A01] using measureReal_box_two (ν := ν) (a := 0) (b := 1) h0 h1
  have hA10_real : μ.real A10 = 1 / 4 := by
    simpa [μ, A10] using measureReal_box_two (ν := ν) (a := 1) (b := 0) h1 h0
  calc ∫ x, F x ∂μ = ∫ x, (A01 ∪ A10).indicator (fun _ => (1 : ℝ)) x ∂μ :=
        integral_congr_ae hae
    _ = μ.real (A01 ∪ A10) := integral_indicator_one hAunion
    _ = μ.real A01 + μ.real A10 := measureReal_union hdisj hA10
    _ = 1 / 2 := by rw [hA01_real, hA10_real]; norm_num

/-- The sample law of a process whose value does not depend on time is the law of the constant
path. -/
private lemma sampleLaw_const_eq_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μt : Measure (ℕ → ℝ)} [IsProbabilityMeasure μt] (ζ : Ω → ℝ) (hζ : Measurable ζ) :
    sampleLaw (fun (_ : ℝ) (ω : Ω) => ζ ω) P μt =
      P.map (fun ω => fun _ : ℕ => ζ ω) := by
  let g : Ω → (ℕ → ℝ) := fun ω _ => ζ ω
  have hg : Measurable g := measurable_pi_iff.2 fun _ => hζ
  have hfst : Measurable (Prod.fst : Ω × (ℕ → ℝ) → Ω) := measurable_fst
  calc
    sampleLaw (fun (_ : ℝ) (ω : Ω) => ζ ω) P μt
        = (P.prod μt).map (g ∘ Prod.fst) := rfl
    _ = ((P.prod μt).map Prod.fst).map g := by rw [← Measure.map_map hg hfst]
    _ = ((μt Set.univ) • P).map g := by rw [Measure.map_fst_prod]
    _ = P.map g := by rw [measure_univ, one_smul]

/-- On [kallenberg2021], Lemma 27.1, a counterexample: in continuous time, the conclusion can fail
if the conditional law is taken given the exactly invariant sets of the space of all paths. The
counterexample has `Ω = Bool`, a fair probability measure, constant paths `X s ω = ζ ω`, the uniform
laws on `[0, n + 1]` as sampling laws, and `η = P ∘ ζ⁻¹`. -/
theorem exists_isStationaryProcess_not_tendstoInLaw_sampleLaw :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ) (μ : ℕ → Measure (ℕ → ℝ)) (η : Ω → Measure ℝ), IsProbabilityMeasure P ∧
      (Measurable fun q : ℝ × Ω ↦ X q.1 q.2) ∧ IsStationaryProcess X P ∧ (∀ n, IsProbabilityMeasure (μ n)) ∧
        Measure.IsAsymptoticallyInvariantOnSequences μ atTop ∧ Measurable η ∧
          HasConditionalLaw ((MeasurableSpace.jointInvariants fun s : ℝ ↦ shiftPath (S := ℝ) s).comap fun ω s ↦ X s ω) (X 0) η P ∧
            ¬ TendstoInLaw (fun (_ : ℕ) (x : ℕ → ℝ) ↦ x) atTop (fun x : ℕ → ℝ ↦ x) (fun n ↦ sampleLaw X P (μ n))
              (P.bind fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ η ω) := by
  classical
  let ζ : Bool → ℝ := fun ω => if ω then 1 else 0
  let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  let ν : ℕ → Measure ℝ := fun n => ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) ((n : ℝ) + 1))
  let X : ℝ → Bool → ℝ := fun _ ω => ζ ω
  let μ : ℕ → Measure (ℕ → ℝ) := fun n => Measure.infinitePi fun _ : ℕ => ν n
  let η₀ : Measure ℝ := P.map ζ
  let η : Bool → Measure ℝ := fun _ => η₀
  have hPprob : IsProbabilityMeasure P := by
    constructor
    simpa [P] using ENNReal.inv_two_add_inv_two
  have : IsProbabilityMeasure P := hPprob
  have hζmeas : Measurable ζ := measurable_from_top
  have hXmeas : Measurable fun q : ℝ × Bool => X q.1 q.2 := by
    change Measurable fun q : ℝ × Bool => ζ q.2
    exact hζmeas.comp measurable_snd
  have hstat : IsStationaryProcess X P := by
    intro t
    have heq : (fun ω => shiftPath t fun s => X s ω) = (fun ω s => X s ω) := by
      funext ω s
      rfl
    rw [heq]
    exact IdentDistrib.refl measurable_from_top.aemeasurable
  have : ∀ n, IsProbabilityMeasure (ν n) := isProbabilityMeasure_cond_volume_Icc
  have hμprob : ∀ n, IsProbabilityMeasure (μ n) := by
    intro n
    dsimp [μ]
    infer_instance
  have : ∀ n, IsProbabilityMeasure (μ n) := hμprob
  have hμai : Measure.IsAsymptoticallyInvariantOnSequences μ atTop := by
    dsimp [μ]
    exact isAsymptoticallyInvariantOnSequences_infinitePi (ν := ν)
      isAsymptoticallyInvariant_cond_volume_Icc
  have hηmeas : Measurable η := measurable_const
  have hη₀prob : IsProbabilityMeasure η₀ := by
    dsimp [η₀]
    infer_instance
  have hη₀zero : η₀ {0} = (2⁻¹ : ℝ≥0∞) := by
    dsimp [η₀]
    rw [Measure.map_apply hζmeas (measurableSet_singleton 0)]
    have hpre : ζ ⁻¹' {0} = {false} := by
      ext ω
      cases ω <;> simp [ζ]
    rw [hpre]
    dsimp [P]
    simp
  have hη₀one : η₀ {1} = (2⁻¹ : ℝ≥0∞) := by
    dsimp [η₀]
    rw [Measure.map_apply hζmeas (measurableSet_singleton 1)]
    have hpre : ζ ⁻¹' {1} = {true} := by
      ext ω
      cases ω <;> simp [ζ]
    rw [hpre]
    dsimp [P]
    simp
  have hcond : HasConditionalLaw ((MeasurableSpace.jointInvariants fun s : ℝ ↦ shiftPath (S := ℝ) s).comap fun ω s ↦ X s ω) (X 0) η P := by
    rw [jointInvariants_shiftPath_real_eq_bot, MeasurableSpace.comap_bot]
    refine ⟨measurable_from_top.aemeasurable, ?_⟩
    intro B hB
    have hX0 : Measurable (X 0) := measurable_from_top
    have hpre : MeasurableSet ((X 0) ⁻¹' B) := hX0 hB
    rw [condExp_bot]
    refine Filter.EventuallyEq.of_eq ?_
    funext ω
    have hint : ∫ x, ((X 0) ⁻¹' B).indicator (fun _ : Bool => (1 : ℝ)) x ∂P = P.real ((X 0) ⁻¹' B) := by
      simp
    rw [hint]
    dsimp [η, η₀, X]
    exact (map_measureReal_apply hζmeas hB).symm
  refine ⟨Bool, ⊤, P, X, μ, η, hPprob, hXmeas, hstat, hμprob, hμai, hηmeas, hcond, ?_⟩
  intro hconv
  let F := samplingPathTestFunction
  have hsample (n : ℕ) : ∫ x, F x ∂(sampleLaw X P (μ n)) = 0 := by
    have hζmeas : Measurable ζ := measurable_from_top
    have hg : Measurable (fun ω : Bool => fun _ : ℕ => ζ ω) :=
      measurable_pi_iff.2 fun _ => hζmeas
    have hmap : sampleLaw X P (μ n) = P.map (fun ω : Bool => fun _ : ℕ => ζ ω) :=
      sampleLaw_const_eq_map (P := P) (μt := μ n) (ζ := ζ) hζmeas
    rw [hmap]
    rw [integral_map hg.aemeasurable F.continuous.aestronglyMeasurable]
    have hzero : ∀ ω : Bool, F (fun _ : ℕ => ζ ω) = 0 := by
      intro ω
      change min (1 : ℝ) |(fun _ : ℕ => ζ ω) 0 - (fun _ : ℕ => ζ ω) 1| = 0
      simp
    rw [show (fun ω : Bool => F (fun _ : ℕ => ζ ω)) = fun _ => (0 : ℝ) from funext hzero]
    exact integral_zero _ _
  have hbind : (P.bind fun ω : Bool => Measure.infinitePi fun _ : ℕ => η ω) =
      Measure.infinitePi fun _ : ℕ => η₀ := by
    dsimp [η]
    rw [Measure.bind_const, measure_univ, one_smul]
  have hlim : ∫ x, F x ∂(P.bind fun ω : Bool => Measure.infinitePi fun _ : ℕ => η ω) = (1 / 2 : ℝ) := by
    rw [hbind]
    exact integral_min_abs_infinitePi_eq_half (ν := η₀) hη₀zero hη₀one
  have hF' : Tendsto (fun n : ℕ => ∫ x, F x ∂(sampleLaw X P (μ n))) atTop
      (𝓝 (∫ x, F x ∂(P.bind fun ω : Bool => Measure.infinitePi fun _ : ℕ => η ω))) :=
    hconv F
  rw [show (fun n : ℕ => ∫ x, F x ∂(sampleLaw X P (μ n))) = fun _ => (0 : ℝ) from funext hsample, hlim] at hF'
  have h0 : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique tendsto_const_nhds hF'
  norm_num at h0

end Kallenberg.Internal.ErgodicTheory
