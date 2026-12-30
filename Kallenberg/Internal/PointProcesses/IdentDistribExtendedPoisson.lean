/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.FixedSitesCountable
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses

/-! # IdentDistribExtendedPoisson

The law of an extended Poisson process is determined by its intensity: two extended Poisson
processes with the same bound intensity are identically distributed. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]

/-- The one-hot vector at an index. -/
private def fibreOneHot {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℝ≥0∞ :=
  fun j => if i = j then 1 else 0

/-- The mean of a zero-or-one extended-real random variable is its probability of being one. -/
private lemma lintegral_eq_measure_eq_one_of_zero_or_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ≥0∞} (hZ : Measurable Z)
    (h01 : ∀ᵐ ω ∂P, Z ω = 0 ∨ Z ω = 1) : ∫⁻ ω, Z ω ∂P = P {ω | Z ω = 1} := by
  have hset : MeasurableSet {ω | Z ω = 1} := measurableSet_eq_fun hZ measurable_const
  have heq : Z =ᵐ[P] {ω | Z ω = 1}.indicator (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [h01] with ω hω
    rcases hω with h | h <;> simp [h]
  rw [lintegral_congr_ae heq, lintegral_indicator_const hset, one_mul]

/-- A finite zero-or-one vector with sum at most one is zero or one-hot almost surely. -/
private lemma ae_mem_zero_oneHot_support {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ≥0∞}
    (h01 : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1)
    (hsum : ∀ᵐ ω ∂P, ∑ i, X i ω ≤ 1) :
    ∀ᵐ ω ∂P, (fun i => X i ω) ∈ insert 0 (Finset.univ.image fibreOneHot) := by
  filter_upwards [ae_all_iff.mpr h01, hsum] with ω hω hsumω
  by_cases hz : (fun i => X i ω) = 0
  · simp [hz]
  · have hex : ∃ i, X i ω ≠ 0 := by
      by_contra h
      apply hz
      funext i
      simpa using not_exists.mp h i
    obtain ⟨i, hi⟩ := hex
    have hi1 : X i ω = 1 := (hω i).resolve_left hi
    have heq : (fun j => X j ω) = fibreOneHot i := by
      funext j
      by_cases hij : i = j
      · subst j
        simp [fibreOneHot, hi1]
      · have hj0 : X j ω = 0 := by
          by_contra hj
          have hj1 : X j ω = 1 := (hω j).resolve_left hj
          have htwo : 2 ≤ ∑ k, X k ω := by
            calc
              2 = X i ω + X j ω := by rw [hi1, hj1]; norm_num
              _ = ∑ k ∈ ({i, j} : Finset ι), X k ω := by simp [hij]
              _ ≤ ∑ k, X k ω := by
                apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                intro k _ _
                exact bot_le
          have : ¬ (2 : ℝ≥0∞) ≤ 1 := by norm_num
          exact this (htwo.trans hsumω)
        simp [fibreOneHot, hij, hj0]
    rw [heq]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))

/-- The probability that a finite zero-or-one vector vanishes, plus the sum of its coordinate
means, is one. -/
private lemma measure_eq_zero_add_sum_lintegral {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ i, Measurable (X i)) (h01 : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1)
    (hsum : ∀ᵐ ω ∂P, ∑ i, X i ω ≤ 1) :
    P {ω | (fun i => X i ω) = 0} + ∑ i, ∫⁻ ω, X i ω ∂P = 1 := by
  have hZ01 : ∀ᵐ ω ∂P, (∑ i, X i ω) = 0 ∨ (∑ i, X i ω) = 1 := by
    filter_upwards [ae_all_iff.mpr h01, hsum] with ω hω hsumω
    by_cases hz : ∀ i, X i ω = 0
    · left
      simp [hz]
    · right
      apply le_antisymm hsumω
      push Not at hz
      obtain ⟨i, hi⟩ := hz
      have hi1 : X i ω = 1 := (hω i).resolve_left hi
      calc
        1 = X i ω := hi1.symm
        _ ≤ ∑ j, X j ω := Finset.single_le_sum (f := fun j => X j ω)
          (fun _ _ => bot_le) (Finset.mem_univ i)
  have hZmeas : Measurable (fun ω => ∑ i, X i ω) := Finset.measurable_fun_sum _ fun i _ => hX i
  have hZint : ∫⁻ ω, (∑ i, X i ω) ∂P = ∑ i, ∫⁻ ω, X i ω ∂P := by
    rw [lintegral_finsetSum]
    intro i _
    exact hX i
  have hsum_one : P {ω | (∑ i, X i ω) = 1} = P {ω | (fun i => X i ω) ≠ 0} := by
    apply measure_congr
    filter_upwards [hZ01] with ω hω
    apply propext
    constructor
    · intro h1 hz
      rw [hz] at h1
      simp at h1
    · intro hn
      rcases hω with h | h
      · exfalso
        apply hn
        funext i
        have hzero : X i ω ≤ ∑ j, X j ω := Finset.single_le_sum (f := fun j => X j ω)
          (fun _ _ => bot_le) (Finset.mem_univ i)
        rw [h] at hzero
        exact le_antisymm hzero bot_le
      · exact h
  have hcomp : P {ω | (fun i => X i ω) = 0} + P {ω | (fun i => X i ω) ≠ 0} = 1 := by
    have hset : MeasurableSet {ω | (fun i => X i ω) = 0} :=
      measurableSet_eq_fun (measurable_pi_iff.mpr hX) measurable_const
    simpa only [Set.compl_ofPred] using prob_add_prob_compl (μ := P) hset
  rw [← hZint, lintegral_eq_measure_eq_one_of_zero_or_one hZmeas hZ01, hsum_one]
  exact hcomp

/-- The law of a finite zero-or-one vector with sum at most one is determined by its coordinate
means. -/
private lemma identDistrib_of_zero_one_of_sum_le_one {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ι → Ω → ℝ≥0∞} {X' : ι → Ω' → ℝ≥0∞}
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (h01 : ∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1)
    (h01' : ∀ i, ∀ᵐ ω ∂P', X' i ω = 0 ∨ X' i ω = 1)
    (hsum : ∀ᵐ ω ∂P, ∑ i, X i ω ≤ 1) (hsum' : ∀ᵐ ω ∂P', ∑ i, X' i ω ≤ 1)
    (hmean : ∀ i, ∫⁻ ω, X i ω ∂P = ∫⁻ ω', X' i ω' ∂P') :
    IdentDistrib (fun ω i => X i ω) (fun ω' i => X' i ω') P P' := by
  classical
  let support : Finset (ι → ℝ≥0∞) := insert 0 (Finset.univ.image fibreOneHot)
  have hmem : ∀ᵐ ω ∂P, (fun i => X i ω) ∈ support := ae_mem_zero_oneHot_support h01 hsum
  have hmem' : ∀ᵐ ω ∂P', (fun i => X' i ω) ∈ support := ae_mem_zero_oneHot_support h01' hsum'
  have hXm : AEMeasurable (fun ω i => X i ω) P := (measurable_pi_iff.mpr hX).aemeasurable
  have hXm' : AEMeasurable (fun ω' i => X' i ω') P' := (measurable_pi_iff.mpr hX').aemeasurable
  have hone (i : ι) : P ((fun ω j => X j ω) ⁻¹' {fibreOneHot i}) = ∫⁻ ω, X i ω ∂P := by
    rw [lintegral_eq_measure_eq_one_of_zero_or_one (hX i) (h01 i)]
    apply measure_congr
    filter_upwards [hmem] with ω hω
    apply propext
    change ((fun j => X j ω) = fibreOneHot i) ↔ X i ω = 1
    constructor
    · intro h
      have hi := congrFun h i
      simpa [fibreOneHot] using hi
    · intro hi
      rcases Finset.mem_insert.mp hω with hz | him
      · have hi0 := congrFun hz i
        simp [hi] at hi0
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp him
        rw [← hj]
        have hji := congrFun hj i
        have hji' : j = i := by
          by_contra hne
          simp [fibreOneHot, hne, hi] at hji
        subst j
        rfl
  have hone' (i : ι) : P' ((fun ω' j => X' j ω') ⁻¹' {fibreOneHot i}) = ∫⁻ ω', X' i ω' ∂P' := by
    rw [lintegral_eq_measure_eq_one_of_zero_or_one (hX' i) (h01' i)]
    apply measure_congr
    filter_upwards [hmem'] with ω hω
    apply propext
    change ((fun j => X' j ω) = fibreOneHot i) ↔ X' i ω = 1
    constructor
    · intro h
      have hi := congrFun h i
      simpa [fibreOneHot] using hi
    · intro hi
      rcases Finset.mem_insert.mp hω with hz | him
      · have hi0 := congrFun hz i
        simp [hi] at hi0
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp him
        rw [← hj]
        have hji := congrFun hj i
        have hji' : j = i := by
          by_contra hne
          simp [fibreOneHot, hne, hi] at hji
        subst j
        rfl
  have hzero : P {ω | (fun i => X i ω) = 0} = P' {ω | (fun i => X' i ω) = 0} := by
    have hz := measure_eq_zero_add_sum_lintegral hX h01 hsum
    have hz' := measure_eq_zero_add_sum_lintegral hX' h01' hsum'
    have hmeans : (∑ i, ∫⁻ ω, X i ω ∂P) = ∑ i, ∫⁻ ω', X' i ω' ∂P' := by
      apply Finset.sum_congr rfl
      intro i _
      exact hmean i
    rw [hmeans] at hz
    have hfin : (∑ i, ∫⁻ ω', X' i ω' ∂P') ≠ ∞ := by
      intro htop
      rw [htop] at hz'
      simp at hz'
    exact (ENNReal.add_left_inj hfin).mp (hz.trans hz'.symm)
  refine ⟨hXm, hXm', ?_⟩
  rw [(Measure.ae_mem_finset_iff_map_eq_sum_dirac hXm).mp hmem,
    (Measure.ae_mem_finset_iff_map_eq_sum_dirac hXm').mp hmem']
  apply Finset.sum_congr rfl
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · change P {ω | (fun i => X i ω) = 0} • Measure.dirac 0 =
      P' {ω | (fun i => X' i ω) = 0} • Measure.dirac 0
    rw [hzero]
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [hone i, hone' i, hmean i]

/-- Two random measures with the same finite evaluation laws are identically distributed. -/
private lemma identDistrib_of_map_eval {R Ω Ω' : Type*} [MeasurableSpace R]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} {Y : Ω → Measure R} {Y' : Ω' → Measure R}
    (hY : Measurable Y) (hY' : Measurable Y')
    (hjoint : ∀ (n : ℕ) (B : Fin n → Set R), (∀ i, MeasurableSet (B i)) →
      P.map (fun ω i => Y ω (B i)) = P'.map (fun ω' i => Y' ω' (B i))) :
    IdentDistrib Y Y' P P' := by
  classical
  have hfinite_eq : ∀ (n : ℕ) (B : Fin n → Set R) (a : Fin n → ℝ≥0∞),
      (∀ i, MeasurableSet (B i)) →
      P (⋂ i, {ω | Y ω (B i) ≤ a i}) = P' (⋂ i, {ω' | Y' ω' (B i) ≤ a i}) := by
    intro n B a hB
    let G : Set (Fin n → ℝ≥0∞) := {x | ∀ i, x i ≤ a i}
    have hG : MeasurableSet G := by
      have hset : G = ⋂ i, {x : Fin n → ℝ≥0∞ | x i ≤ a i} := by
        ext x
        simp [G]
      rw [hset]
      exact MeasurableSet.iInter fun i => measurableSet_Iic.preimage (measurable_pi_apply i)
    have hvec : Measurable (fun ω i => Y ω (B i)) :=
      measurable_pi_iff.mpr fun i => (Measure.measurable_coe (hB i)).comp hY
    have hvec' : Measurable (fun ω' i => Y' ω' (B i)) :=
      measurable_pi_iff.mpr fun i => (Measure.measurable_coe (hB i)).comp hY'
    have hmap := congrArg (fun ρ : Measure (Fin n → ℝ≥0∞) => ρ G) (hjoint n B hB)
    rw [Measure.map_apply hvec hG, Measure.map_apply hvec' hG] at hmap
    have hpre : (fun ω i => Y ω (B i)) ⁻¹' G = ⋂ i, {ω | Y ω (B i) ≤ a i} := by
      ext ω
      simp [G, Set.mem_iInter]
    have hpre' : (fun ω' i => Y' ω' (B i)) ⁻¹' G = ⋂ i, {ω' | Y' ω' (B i) ≤ a i} := by
      ext ω'
      simp [G, Set.mem_iInter]
    rwa [hpre, hpre'] at hmap
  let π : Set (Set (Measure R)) :=
    {t | ∃ (n : ℕ) (B : Fin n → Set R) (a : Fin n → ℝ≥0∞),
      (∀ i, MeasurableSet (B i)) ∧
      t = ⋂ i, (fun ν : Measure R => ν (B i)) ⁻¹' Set.Iic (a i)}
  have hπ_meas : ∀ t ∈ π, MeasurableSet t := by
    rintro t ⟨n, B, a, hB, rfl⟩
    exact MeasurableSet.iInter fun i =>
      measurableSet_Iic.preimage (Measure.measurable_coe (hB i))
  have hπ_gen : (inferInstance : MeasurableSpace (Measure R)) = MeasurableSpace.generateFrom π := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hπ_meas)
    refine iSup₂_le fun B hB => ?_
    rw [borel_eq_generateFrom_Iic ℝ≥0∞, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro t ⟨u, ⟨a, rfl⟩, rfl⟩
    refine ⟨1, fun _ : Fin 1 => B, fun _ : Fin 1 => a, fun _ => hB, ?_⟩
    ext ν
    simp
  have hπ_pi : IsPiSystem π := by
    rintro t1 ⟨n, B1, a1, hB1, rfl⟩ t2 ⟨m, B2, a2, hB2, rfl⟩ _
    refine ⟨n + m, Fin.append B1 B2, Fin.append a1 a2, ?_, ?_⟩
    · intro i
      exact Fin.addCases (fun j => by simpa using hB1 j) (fun j => by simpa using hB2 j) i
    · ext ν
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩ k
        refine Fin.addCases ?_ ?_ k
        · intro j
          simpa using h1 j
        · intro j
          simpa using h2 j
      · intro h
        constructor
        · intro j
          simpa using h (Fin.castAdd m j)
        · intro j
          simpa using h (Fin.natAdd n j)
  have hπ_eq : ∀ t ∈ π, (P.map Y) t = (P'.map Y') t := by
    rintro t ⟨n, B, a, hB, rfl⟩
    have ht_meas : MeasurableSet (⋂ i, (fun ν : Measure R => ν (B i)) ⁻¹' Set.Iic (a i)) :=
      hπ_meas _ ⟨n, B, a, hB, rfl⟩
    rw [Measure.map_apply hY ht_meas, Measure.map_apply hY' ht_meas]
    have hpre : Y ⁻¹' (⋂ i, (fun ν : Measure R => ν (B i)) ⁻¹' Set.Iic (a i)) =
        ⋂ i, {ω | Y ω (B i) ≤ a i} := by
      ext ω
      simp [Set.mem_iInter]
    have hpre' : Y' ⁻¹' (⋂ i, (fun ν : Measure R => ν (B i)) ⁻¹' Set.Iic (a i)) =
        ⋂ i, {ω' | Y' ω' (B i) ≤ a i} := by
      ext ω'
      simp [Set.mem_iInter]
    rw [hpre, hpre']
    exact hfinite_eq n B a hB
  refine ⟨hY.aemeasurable, hY'.aemeasurable, ?_⟩
  refine Measure.ext_of_generateFrom_of_cover_subset (S := π) (T := {Set.univ})
    hπ_gen hπ_pi ?_ (Set.countable_singleton _) ?_ ?_ ?_
  · rintro _ rfl
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, ?_⟩
    ext ν
    simp
  · simp
  · simp
  · intro t ht
    exact hπ_eq t ht

/-- The law of a random measure with zero-or-one masses and total mass at most one is determined
by its intensity. -/
private lemma identDistrib_of_zero_one_randomMeasure {R Ω Ω' : Type*} [MeasurableSpace R]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω → Measure R} {Y' : Ω' → Measure R}
    {ρ : Measure R} (hY : Measurable Y) (hY' : Measurable Y')
    (h01 : ∀ B, MeasurableSet B → ∀ᵐ ω ∂P, Y ω B = 0 ∨ Y ω B = 1)
    (h01' : ∀ B, MeasurableSet B → ∀ᵐ ω' ∂P', Y' ω' B = 0 ∨ Y' ω' B = 1)
    (huniv : ∀ᵐ ω ∂P, Y ω Set.univ ≤ 1) (huniv' : ∀ᵐ ω' ∂P', Y' ω' Set.univ ≤ 1)
    (hmean : ∀ B, MeasurableSet B → ∫⁻ ω, Y ω B ∂P = ρ B)
    (hmean' : ∀ B, MeasurableSet B → ∫⁻ ω', Y' ω' B ∂P' = ρ B) :
    IdentDistrib Y Y' P P' := by
  classical
  apply identDistrib_of_map_eval hY hY'
  intro n B hB
  let Pat := Fin n → Bool
  let D0 : Pat → Set R := fun b => ⋂ i, if b i then B i else (B i)ᶜ
  let D : Pat → Set R := D0
  have hD_meas : ∀ σ : Pat, MeasurableSet (D σ) := by
    intro σ
    refine MeasurableSet.iInter fun i => ?_
    cases hb : σ i
    · simpa [D, D0, hb] using (hB i).compl
    · simpa [D, D0, hb] using hB i
  have hD_pair : Pairwise (Function.onFun Disjoint D) := by
    intro σ τ hne
    have hdiff : ∃ i, σ i ≠ τ i := by
      by_contra h
      apply hne
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hdiff
    change Disjoint (D σ) (D τ)
    rw [Set.disjoint_left]
    intro x hxσ hxτ
    have hσ := Set.mem_iInter.mp hxσ i
    have hτ := Set.mem_iInter.mp hxτ i
    cases hs : σ i <;> cases ht : τ i
    · exact hi (by rw [hs, ht])
    · simp [hs] at hσ
      simp [ht] at hτ
      exact hσ hτ
    · simp [hs] at hσ
      simp [ht] at hτ
      exact hτ hσ
    · exact hi (by rw [hs, ht])
  have hD_union : (⋃ σ : Pat, D σ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    let b : Pat := fun i => decide (x ∈ B i)
    apply Set.mem_iUnion.mpr
    refine ⟨b, ?_⟩
    simp only [D, D0, Set.mem_iInter]
    intro i
    by_cases hi : x ∈ B i
    · have hbi : b i = true := by simp [b, hi]
      simp [hbi, hi]
    · have hbi : b i = false := by simp [b, hi]
      simp [hbi, hi]
  have hsum_eq (m : Measure R) : (∑ σ : Pat, m (D σ)) = m Set.univ := by
    have hbi := measure_biUnion_finset (μ := m) (s := (Finset.univ : Finset Pat)) (f := D)
      (hd := fun σ _ τ _ hστ => hD_pair hστ) (hm := fun σ _ => hD_meas σ)
    simpa [hD_union] using hbi.symm
  have hX : ∀ σ : Pat, Measurable (fun ω => Y ω (D σ)) := fun σ =>
    (Measure.measurable_coe (hD_meas σ)).comp hY
  have hX' : ∀ σ : Pat, Measurable (fun ω' => Y' ω' (D σ)) := fun σ =>
    (Measure.measurable_coe (hD_meas σ)).comp hY'
  have hX01 : ∀ σ : Pat, ∀ᵐ ω ∂P, Y ω (D σ) = 0 ∨ Y ω (D σ) = 1 := fun σ => h01 _ (hD_meas σ)
  have hX01' : ∀ σ : Pat, ∀ᵐ ω' ∂P', Y' ω' (D σ) = 0 ∨ Y' ω' (D σ) = 1 := fun σ =>
    h01' _ (hD_meas σ)
  have hXsum : ∀ᵐ ω ∂P, ∑ σ : Pat, Y ω (D σ) ≤ 1 := by
    filter_upwards [huniv] with ω hω
    rwa [hsum_eq]
  have hXsum' : ∀ᵐ ω' ∂P', ∑ σ : Pat, Y' ω' (D σ) ≤ 1 := by
    filter_upwards [huniv'] with ω hω
    rwa [hsum_eq]
  have hXmean : ∀ σ : Pat, ∫⁻ ω, Y ω (D σ) ∂P = ∫⁻ ω', Y' ω' (D σ) ∂P' := by
    intro σ
    rw [hmean _ (hD_meas σ), hmean' _ (hD_meas σ)]
  have hjointD : IdentDistrib (fun ω (σ : Pat) => Y ω (D σ))
      (fun ω' (σ : Pat) => Y' ω' (D σ)) P P' :=
    identDistrib_of_zero_one_of_sum_le_one hX hX' hX01 hX01' hXsum hXsum' hXmean
  have hB_union (i : Fin n) : B i = ⋃ σ : {σ : Pat // σ i = true}, D σ.1 := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      let b : Pat := fun j => decide (x ∈ B j)
      have hbi : b i = true := by simp [b, hx]
      let σ : {σ : Pat // σ i = true} := ⟨b, hbi⟩
      refine ⟨σ, ?_⟩
      have hx' : x ∈ D0 b := by
        simp only [D0, Set.mem_iInter]
        intro j
        by_cases hj : x ∈ B j
        · have hbj : b j = true := by simp [b, hj]
          simp [hbj, hj]
        · have hbj : b j = false := by simp [b, hj]
          simp [hbj, hj]
      simpa [D, σ] using hx'
    · rintro ⟨σ, hxD⟩
      have hx' : x ∈ D0 σ.1 := hxD
      have hi : σ.1 i = true := σ.2
      have := Set.mem_iInter.mp hx' i
      simpa [D, D0, hi] using this
  have hsum_any (m : Measure R) (i : Fin n) :
      (∑ σ : {σ : Pat // σ i = true}, m (D σ.1)) = m (B i) := by
    have hbi := measure_biUnion_finset (μ := m)
      (s := (Finset.univ : Finset {σ : Pat // σ i = true}))
      (f := fun σ : {σ : Pat // σ i = true} => D σ.1)
      (hd := fun σ _ τ _ hστ => @hD_pair σ.1 τ.1 (fun h => hστ (Subtype.ext h)))
      (hm := fun σ _ => hD_meas σ.1)
    rw [hB_union i, ← hbi]
    congr 1
    simp
  let F : (Pat → ℝ≥0∞) → (Fin n → ℝ≥0∞) := fun x i =>
    ∑ σ : {σ : Pat // σ i = true}, x σ.1
  have hF_meas : Measurable F := by
    refine measurable_pi_iff.2 fun i => ?_
    exact Finset.measurable_sum Finset.univ fun σ _ => measurable_pi_apply σ.1
  have hjoint_meas : Measurable (fun ω (σ : Pat) => Y ω (D σ)) := measurable_pi_iff.2 hX
  have hjoint'_meas : Measurable (fun ω' (σ : Pat) => Y' ω' (D σ)) := measurable_pi_iff.2 hX'
  have hcomp : (fun ω i => Y ω (B i)) = F ∘ (fun ω (σ : Pat) => Y ω (D σ)) := by
    funext ω i
    exact (hsum_any (Y ω) i).symm
  have hcomp' : (fun ω' i => Y' ω' (B i)) = F ∘ (fun ω' (σ : Pat) => Y' ω' (D σ)) := by
    funext ω' i
    exact (hsum_any (Y' ω') i).symm
  calc
    P.map (fun ω i => Y ω (B i)) = P.map (F ∘ (fun ω (σ : Pat) => Y ω (D σ))) := by rw [hcomp]
    _ = (P.map (fun ω (σ : Pat) => Y ω (D σ))).map F := by
      rw [Measure.map_map hF_meas hjoint_meas]
    _ = (P'.map (fun ω' (σ : Pat) => Y' ω' (D σ))).map F := by rw [hjointD.map_eq]
    _ = P'.map (fun ω' i => Y' ω' (B i)) := by
      rw [Measure.map_map hF_meas hjoint'_meas, ← hcomp']

/-- A marked-process restriction to one site has zero-or-one masses almost surely. -/
lemma ae_eq_zero_or_one_restrict_fibre {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T]
    [Bornology T] [LocalizedSpace T]
    {P : Measure Ω} {ξ : Ω → Measure (S × T)}
    (hξ : IsMarkedPointProcess ξ P) (s : S) (B : Set (S × T)) (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, (ξ ω).restrict ({s} ×ˢ Set.univ) B = 0 ∨
      (ξ ω).restrict ({s} ×ˢ Set.univ) B = 1 := by
  have hpt := hξ.toIsPointProcess
  filter_upwards [hξ.ae_le_one, hpt.ae_isPointMeasure, hpt.ae_isBoundedlyFinite]
    with ω hle hpm hbf
  have hYbf : ((ξ ω).restrict ({s} ×ˢ Set.univ)).IsBoundedlyFinite := by
    rw [Measure.isBoundedlyFinite_iff_measurable]
    intro C hC hCb
    rw [Measure.restrict_apply hC]
    exact hbf.measure_lt_top_of_isBounded (hCb.subset Set.inter_subset_left)
  have hYpm : ((ξ ω).restrict ({s} ×ˢ Set.univ)).IsPointMeasure := by
    intro C hC hCb
    obtain ⟨n, hn⟩ := hpm (C ∩ {s} ×ˢ Set.univ)
      (hC.inter ((measurableSet_singleton s).prod MeasurableSet.univ))
      (hCb.subset Set.inter_subset_left)
    refine ⟨n, ?_⟩
    rw [Measure.restrict_apply hC, hn]
  let _ : ((ξ ω).restrict ({s} ×ˢ Set.univ)).IsBoundedlyFinite := hYbf
  obtain ⟨n, hn⟩ := (Measure.isPointMeasure_iff_ennat _).mp hYpm B hB
  have hleB : (n : ℝ≥0∞) ≤ 1 := by
    rw [← hn, Measure.restrict_apply hB]
    exact (measure_mono Set.inter_subset_right).trans (hle s)
  have hn1 : n ≤ 1 := by exact_mod_cast hleB
  have htop : n ≠ ⊤ := by
    intro ht
    subst n
    simp at hn1
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hm] at hn1 hn
  have hm1 : m ≤ 1 := by exact_mod_cast hn1
  have hm01 : m = 0 ∨ m = 1 := by omega
  rw [hn]
  rcases hm01 with rfl | rfl <;> simp

/-- [kallenberg2021], before Theorem 15.10: the law of an extended Poisson process is determined
by its intensity. -/
theorem identDistrib_of_isExtendedPoissonProcess {Ω Ω' S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
    [LocalizedSpace S] [MeasurableSpace T] [StandardBorelSpace T] [Bornology T]
    [LocalizedSpace T] {ξ : Ω → Measure (S × T)} {ξ' : Ω' → Measure (S × T)}
    (hξ : IsExtendedPoissonProcess ξ P) (hξ' : IsExtendedPoissonProcess ξ' P')
    (h : P.bind ξ = P'.bind ξ') : IdentDistrib ξ ξ' P P' := by
  classical
  have hcompl' := hξ'.isPoissonProcess_compl
  have hparts' := hξ'.iIndepFun_parts
  rw [← h] at hcompl' hparts'
  let μ := P.bind ξ
  let D := μ.fixedSites
  have hDcount : D.Countable := countable_fixedSites hξ.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure
  let _ : Countable D := hDcount.to_subtype
  have hDmeas : MeasurableSet D := hDcount.measurableSet
  let A : Option D → Set (S × T) := fun o =>
    o.elim Dᶜ (fun s => {s.1}) ×ˢ Set.univ
  have hA_meas (o : Option D) : MeasurableSet (A o) := by
    cases o with
    | none => exact hDmeas.compl.prod MeasurableSet.univ
    | some s => exact (measurableSet_singleton s.1).prod MeasurableSet.univ
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro o q hoq
    cases o with
    | none =>
      cases q with
      | none => exact (hoq rfl).elim
      | some s =>
        rw [Function.onFun, Set.disjoint_left]
        rintro ⟨x, t⟩ hx hxs
        have hxD : x ∈ Dᶜ := hx.1
        have hxs' : x = s.1 := by simpa [A] using hxs.1
        exact hxD (hxs'.symm ▸ s.2)
    | some s =>
      cases q with
      | none =>
        rw [Function.onFun, Set.disjoint_left]
        rintro ⟨x, t⟩ hxs hx
        have hxD : x ∈ Dᶜ := hx.1
        have hxs' : x = s.1 := by simpa [A] using hxs.1
        exact hxD (hxs'.symm ▸ s.2)
      | some q =>
        rw [Function.onFun, Set.disjoint_left]
        rintro ⟨x, t⟩ hxs hxq
        have hxs' : x = s.1 := by simpa [A] using hxs.1
        have hxq' : x = q.1 := by simpa [A] using hxq.1
        apply hoq
        have hs : s = q := Subtype.ext (hxs'.symm.trans hxq')
        rw [hs]
  have hA_union : (⋃ o, A o) = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨x, t⟩
    by_cases hx : x ∈ D
    · apply Set.mem_iUnion.mpr
      refine ⟨some ⟨x, hx⟩, ?_⟩
      simp [A]
    · apply Set.mem_iUnion.mpr
      refine ⟨none, ?_⟩
      simp [A, hx]
  have hdecomp (ν : Measure (S × T)) :
      ν = Measure.sum (fun o => ν.restrict (A o)) := by
    calc
      ν = ν.restrict Set.univ := Measure.restrict_univ.symm
      _ = ν.restrict (⋃ o, A o) := by rw [hA_union]
      _ = Measure.sum (fun o => ν.restrict (A o)) := Measure.restrict_iUnion hA_disj hA_meas
  let F : (Option D → Measure (S × T)) → Measure (S × T) := fun f => Measure.sum f
  have hF_meas : Measurable F := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    dsimp only [F]
    simp_rw [Measure.sum_apply _ hB]
    apply Measurable.tsum
    intro o
    exact (Measure.measurable_coe hB).comp (measurable_pi_apply o)
  let parts : Option D → Ω → Measure (S × T) := fun o ω => (ξ ω).restrict (A o)
  let parts' : Option D → Ω' → Measure (S × T) := fun o ω' => (ξ' ω').restrict (A o)
  have hp_meas (o : Option D) : Measurable (parts o) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have heq : (fun ω => (parts o ω) B) = fun ω => (ξ ω) (B ∩ A o) := by
      funext ω
      rw [Measure.restrict_apply hB]
    rw [heq]
    exact (Measure.measurable_coe (hB.inter (hA_meas o))).comp
      hξ.isMarkedPointProcess.measurable
  have hp'_meas (o : Option D) : Measurable (parts' o) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have heq : (fun ω' => (parts' o ω') B) = fun ω' => (ξ' ω') (B ∩ A o) := by
      funext ω'
      rw [Measure.restrict_apply hB]
    rw [heq]
    exact (Measure.measurable_coe (hB.inter (hA_meas o))).comp
      hξ'.isMarkedPointProcess.measurable
  have hmean (s : D) (B : Set (S × T)) (hB : MeasurableSet B) :
      ∫⁻ ω, parts (some s) ω B ∂P = (μ.restrict ({s.1} ×ˢ Set.univ)) B := by
    calc
      ∫⁻ ω, parts (some s) ω B ∂P = ∫⁻ ω, (ξ ω) (B ∩ {s.1} ×ˢ Set.univ) ∂P := by
        congr with ω
        exact Measure.restrict_apply hB
      _ = μ (B ∩ {s.1} ×ˢ Set.univ) :=
        (Measure.bind_apply (hB.inter ((measurableSet_singleton s.1).prod MeasurableSet.univ))
          hξ.isMarkedPointProcess.measurable.aemeasurable).symm
      _ = (μ.restrict ({s.1} ×ˢ Set.univ)) B := (Measure.restrict_apply hB).symm
  have hmean' (s : D) (B : Set (S × T)) (hB : MeasurableSet B) :
      ∫⁻ ω', parts' (some s) ω' B ∂P' = (μ.restrict ({s.1} ×ˢ Set.univ)) B := by
    calc
      ∫⁻ ω', parts' (some s) ω' B ∂P' = ∫⁻ ω', (ξ' ω') (B ∩ {s.1} ×ˢ Set.univ) ∂P' := by
        congr with ω'
        exact Measure.restrict_apply hB
      _ = P'.bind ξ' (B ∩ {s.1} ×ˢ Set.univ) :=
        (Measure.bind_apply (hB.inter ((measurableSet_singleton s.1).prod MeasurableSet.univ))
          hξ'.isMarkedPointProcess.measurable.aemeasurable).symm
      _ = μ (B ∩ {s.1} ×ˢ Set.univ) :=
        congrArg (fun ν : Measure (S × T) => ν (B ∩ {s.1} ×ˢ Set.univ)) h.symm
      _ = (μ.restrict ({s.1} ×ˢ Set.univ)) B := (Measure.restrict_apply hB).symm
  have hpart_law (o : Option D) : IdentDistrib (parts o) (parts' o) P P' := by
    cases o with
    | none =>
      exact identDistrib_of_isPoissonProcess hξ.isPoissonProcess_compl hcompl'
    | some s =>
      apply identDistrib_of_zero_one_randomMeasure (hp_meas (some s)) (hp'_meas (some s))
      · intro B hB
        exact ae_eq_zero_or_one_restrict_fibre hξ.isMarkedPointProcess s.1 B hB
      · intro B hB
        exact ae_eq_zero_or_one_restrict_fibre hξ'.isMarkedPointProcess s.1 B hB
      · filter_upwards [hξ.isMarkedPointProcess.ae_le_one] with ω hω
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact hω s.1
      · filter_upwards [hξ'.isMarkedPointProcess.ae_le_one] with ω hω
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact hω s.1
      · exact hmean s
      · exact hmean' s
  have hjoint : IdentDistrib (fun ω o => parts o ω) (fun ω' o => parts' o ω') P P' := by
    refine ⟨(measurable_pi_iff.mpr hp_meas).aemeasurable,
      (measurable_pi_iff.mpr hp'_meas).aemeasurable, ?_⟩
    rw [hξ.iIndepFun_parts.map_fun_eq_infinitePi_map hp_meas,
      hparts'.map_fun_eq_infinitePi_map hp'_meas]
    congr 1
    funext o
    exact (hpart_law o).map_eq
  have hcomp := hjoint.comp hF_meas
  have heq : F ∘ (fun ω o => parts o ω) = ξ := by
    funext ω
    simpa only [Function.comp_apply, F, parts] using (hdecomp (ξ ω)).symm
  have heq' : F ∘ (fun ω' o => parts' o ω') = ξ' := by
    funext ω'
    simpa only [Function.comp_apply, F, parts'] using (hdecomp (ξ' ω')).symm
  rwa [heq, heq'] at hcomp

end Kallenberg.Internal.PointProcesses
