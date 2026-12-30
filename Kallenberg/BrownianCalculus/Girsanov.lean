/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.InverseDensityIntegrability
public import Kallenberg.Internal.BrownianCalculus.GirsanovDriftTransformation
public import Kallenberg.Internal.BrownianCalculus.GirsanovSemimartingales
public import Kallenberg.Internal.BrownianCalculus.GirsanovIntegrals
public import Kallenberg.Internal.BrownianCalculus.GirsanovIntegralTransformation
public import Kallenberg.Internal.BrownianCalculus.GirsanovBrownianMotion
public import Kallenberg.Internal.BrownianCalculus.GeneralGirsanovSemimartingales
public import Kallenberg.Internal.BrownianCalculus.GeneralGirsanovIntegrals
public import Kallenberg.Internal.BrownianCalculus.GeneralGirsanovIntegralTransformation
public import Kallenberg.Internal.BrownianCalculus.GeneralGirsanovBrownianMotion

/-! # Girsanov transformations and preservation of semimartingales

[kallenberg2021], 19.20, 19.21. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 19.20 and 19.21: transformation of the drift, preservation properties -/

section Girsanov

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure Q] [𝓕.IsRightContinuous] in
/-- Check of `girsanovTransform`: if `Z` is continuous and `C` is continuous of locally finite
variation, almost surely for `P`, then almost surely for `Q` the integral `∫_0^t Z⁻¹ |dC|` is finite
for every `t`. -/
theorem ae_forall_lintegral_inv_lt_top_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {C : ℝ≥0 → Ω → ℝ} (hCc : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω)
    (hC : HasLocallyFiniteVariation P C) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖(Z s ω)⁻¹‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) < ∞ := by
  exact Kallenberg.Internal.BrownianCalculus.ae_forall_lintegral_inv_lt_top_of_isLocalDensity h𝓕 hZ hZc hCc hC

/-- [kallenberg2021], Theorem 19.20 (Girsanov, van Schuppen, Wong): let `Q = Z_t · P` on `𝓕 t` for
every `t`, where `Z` is continuous almost surely for `P`, and let `M` be a continuous local
martingale for `P`, with `C = [M, Z]` computed for `P`. Then `M̃ = M - Z⁻¹ · [M, Z]` is a continuous
local martingale for `Q` and the same filtration, which is right-continuous and complete for `P`. -/
theorem isContinuousLocalMartingale_girsanovTransform (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {M C : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hC : IsCovariation 𝓕 P M Z C) : IsContinuousLocalMartingale 𝓕 Q (girsanovTransform M Z C) := by
  exact Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_girsanovTransform h𝓕 hZ hZc hM hC

/-- [kallenberg2021], Theorem 19.20, with no completeness, so that `Q` need not be absolutely
continuous with respect to `P` on the whole σ-field. The paths of `Z`, `M` and `C = [M, Z]` are
continuous, and those of `C` have locally finite variation, for every `ω`: a null set for `P` which
depends on the whole future could have positive measure for `Q`. -/
theorem isContinuousLocalMartingale_girsanovTransform_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    {M C : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hC : IsCovariation 𝓕 P M Z C)
    (hCc : ∀ ω, Continuous fun t ↦ C t ω) (hCv : ∀ ω, LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ) :
    IsContinuousLocalMartingale 𝓕 Q (girsanovTransform M Z C) := by
  exact Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_girsanovTransform_of_continuous hZ hZc hM hMc hC hCc hCv

/-- [kallenberg2021], Proposition 19.21 (i): if `Q = Z_t · P` on `𝓕 t` for every `t`, where `Z` is
continuous almost surely for `P`, then a continuous semi-martingale `X` for `P` is one for `Q`, with
the same filtration. -/
theorem isContinuousSemimartingale_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {X : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X) :
    IsContinuousSemimartingale 𝓕 Q X := by
  exact Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingale_of_isLocalDensity h𝓕 hZ hZc hX

/-- [kallenberg2021], Proposition 19.21 (i), `[X]_P = [X]_Q` almost surely for `Q`, and more
generally `[X, Y]_P = [X, Y]_Q`. If `C` is a version of `[X, Y]` for `P`, then the versions of
`[X, Y]` for `Q` are the processes equal to `C` almost surely for `Q`, at all times together. The
covariation for `Q` is taken for the filtration completed for `Q`. -/
theorem isSemimartingaleCovariation_completed_iff_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {X Y C : ℝ≥0 → Ω → ℝ} (hC : IsSemimartingaleCovariation 𝓕 P X Y C)
    (C' : ℝ≥0 → Ω → ℝ) :
    IsSemimartingaleCovariation (𝓕.completed Q) Q.completion X Y C' ↔ Indistinguishable Q C' C := by
  exact Kallenberg.Internal.BrownianCalculus.isSemimartingaleCovariation_completed_iff_indistinguishable h𝓕 hZ hZc hC C'

/-- [kallenberg2021], Proposition 19.21 (ii): `L_P(X) ⊆ L_Q(X)`, and `(V · X)_P = (V · X)_Q` almost
surely for `Q`, for every `V` in `L_P(X)`. If `Y` is a version of the integral for `P`, then the
versions of the integral for `Q` are the processes equal to `Y` almost surely for `Q`, at all times
together. The class `L_Q(X)` and the integral for `Q` are taken for the filtration completed for
`Q`. -/
theorem isSemimartingaleIntegrand_and_isSemimartingaleIntegral_completed (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {X V : ℝ≥0 → Ω → ℝ} (hV : IsSemimartingaleIntegrand 𝓕 P X V) :
    IsSemimartingaleIntegrand (𝓕.completed Q) Q.completion X V ∧ ∀ Y : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X V Y →
      ∀ Y' : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral (𝓕.completed Q) Q.completion X V Y' ↔ Indistinguishable Q Y' Y := by
  exact Kallenberg.Internal.BrownianCalculus.isSemimartingaleIntegrand_and_isSemimartingaleIntegral_completed h𝓕 hZ hZc hV

/-- [kallenberg2021], Proposition 19.21 (iii), for `V` in `L_P(M)`: let `M` be a continuous local
martingale for `P`, and `I = V · M`, `C = [M, Z]`, `D = [I, Z]`, all computed for `P`. Then
`(V · M)~ = V · M̃` almost surely for `Q`: the process `I - Z⁻¹ · D` is a version of the integral of
`V` with respect to `M - Z⁻¹ · C`, for `Q` and the filtration completed for `Q`. In particular `V`
is in `L_Q(M̃)`. -/
theorem isStochasticIntegral_girsanovTransform (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {M V I C D : ℝ≥0 → Ω → ℝ} (hI : IsStochasticIntegral 𝓕 P M V I)
    (hC : IsCovariation 𝓕 P M Z C) (hD : IsCovariation 𝓕 P I Z D) :
    IsStochasticIntegral (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V (girsanovTransform I Z D) := by
  exact Kallenberg.Internal.BrownianCalculus.isStochasticIntegral_girsanovTransform h𝓕 hZ hZc hI hC hD

/-- [kallenberg2021], Proposition 19.21 (iii), "whenever either side exists": let `M` be a
continuous local martingale for `P`, and `C = [M, Z]`. For a progressive `V`, not assumed in
`L_P(M)`, `V` is in `L_Q(M)` iff it is in `L_Q(M̃)`. Then `(V · M)~ = V · M̃`, where `Y = V · M` and
`D = [Y, Z]` are now computed for `Q`, for which `M` and `Z` are semi-martingales. All notions for
`Q` are for the filtration completed for `Q`. -/
theorem isStochasticIntegral_girsanovTransform_of_isSemimartingaleIntegrand (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {M C : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hC : IsCovariation 𝓕 P M Z C) (V : ℝ≥0 → Ω → ℝ) :
    (IsSemimartingaleIntegrand (𝓕.completed Q) Q.completion M V ↔
      IsMartingaleIntegrand (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V) ∧
      (IsSemimartingaleIntegrand (𝓕.completed Q) Q.completion M V → ∀ Y D : ℝ≥0 → Ω → ℝ,
        IsSemimartingaleIntegral (𝓕.completed Q) Q.completion M V Y →
          IsSemimartingaleCovariation (𝓕.completed Q) Q.completion Y Z D →
            IsStochasticIntegral (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V (girsanovTransform Y Z D)) := by
  exact Kallenberg.Internal.BrownianCalculus.isStochasticIntegral_girsanovTransform_of_isSemimartingaleIntegrand h𝓕 hZ hZc hM hC V

/-- [kallenberg2021], after Proposition 19.21: if `B` is an `𝓕`-Brownian motion in `ℝ^d` for `P`,
then the process `B̃`, with coordinates `B^i - Z⁻¹ · [B^i, Z]`, is an `𝓕`-Brownian motion for `Q`.
Here `C i = [B^i, Z]` is computed for `P`. -/
theorem isFiltrationBrownianVec_girsanovTransform (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFiltrationBrownianVec 𝓕 P B) {C : Fin d → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i, IsCovariation 𝓕 P (fun t ω ↦ B t ω i) Z (C i)) :
    IsFiltrationBrownianVec 𝓕 Q fun t ω ↦ WithLp.toLp 2 fun i ↦ girsanovTransform (fun t ω ↦ B t ω i) Z (C i) t ω := by
  exact Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianVec_girsanovTransform h𝓕 hZ hZc hB hC

/-! The same results with no completeness. The measure `Q` need not be absolutely continuous with
respect to `P` on the whole σ-field. The paths are regular for every `ω`. Integrals for `P` are
taken for the filtration completed for `P`, those for `Q` for the filtration completed for `Q`. -/

omit [IsProbabilityMeasure Q] [𝓕.IsRightContinuous] in
/-- Check of `girsanovTransform`, with no completeness: `Z` and `C` are continuous for every `ω`,
and `C` is adapted and has locally finite variation almost surely for `P`. Then almost surely for
`Q` the integral `∫_0^t Z⁻¹ |dC|` is finite for every `t`. -/
theorem ae_forall_lintegral_inv_lt_top_of_isLocalDensity_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    {C : ℝ≥0 → Ω → ℝ} (hCa : Adapted 𝓕 C) (hCc : ∀ ω, Continuous fun t ↦ C t ω) (hC : HasLocallyFiniteVariation P C) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖(Z s ω)⁻¹‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) < ∞ := by
  exact Kallenberg.Internal.BrownianCalculus.ae_forall_lintegral_inv_lt_top_of_isLocalDensity_of_continuous hZ hZc hCa hCc hC

/-- [kallenberg2021], Proposition 19.21 (i), with no completeness: if `Z` and `X` are continuous for
every `ω`, and `X` is a semi-martingale for `P`, then it is one for `Q`, with the same filtration.
-/
theorem isContinuousSemimartingale_of_isLocalDensity_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X) (hXc : ∀ ω, Continuous fun t ↦ X t ω) :
    IsContinuousSemimartingale 𝓕 Q X := by
  exact Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingale_of_isLocalDensity_of_continuous hZ hZc hX hXc

/-- [kallenberg2021], Proposition 19.21 (i), `[X, Y]_P = [X, Y]_Q`, with no completeness: `C` is a
version of `[X, Y]` for `P` and the filtration `𝓕`, and `Z`, `X`, `Y` and `C` are continuous for
every `ω`. -/
theorem isSemimartingaleCovariation_completed_iff_indistinguishable_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) {X Y C : ℝ≥0 → Ω → ℝ}
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hYc : ∀ ω, Continuous fun t ↦ Y t ω)
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) (hCc : ∀ ω, Continuous fun t ↦ C t ω) (C' : ℝ≥0 → Ω → ℝ) :
    IsSemimartingaleCovariation (𝓕.completed Q) Q.completion X Y C' ↔ Indistinguishable Q C' C := by
  exact Kallenberg.Internal.BrownianCalculus.isSemimartingaleCovariation_completed_iff_indistinguishable_of_continuous hZ hZc hXc hYc hC hCc C'

/-- [kallenberg2021], Proposition 19.21 (ii), with no completeness: let `Z` and the semi-martingale
`X` be continuous for every `ω`, and `V` progressive for `𝓕`. If `V` is in `L_P(X)`, it is in
`L_Q(X)`. If a version `Y` of the integral for `P` is adapted to `𝓕` and continuous for every `ω`,
then it is a version of the integral for `Q`. -/
theorem isSemimartingaleIntegrand_and_isSemimartingaleIntegral_completed_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) {X V : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hVp : IsStronglyProgressive 𝓕 V)
    (hV : IsSemimartingaleIntegrand (𝓕.completed P) P.completion X V) :
    IsSemimartingaleIntegrand (𝓕.completed Q) Q.completion X V ∧ ∀ Y : ℝ≥0 → Ω → ℝ, Adapted 𝓕 Y → (∀ ω, Continuous fun t ↦ Y t ω) →
      IsSemimartingaleIntegral (𝓕.completed P) P.completion X V Y →
        ∀ Y' : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral (𝓕.completed Q) Q.completion X V Y' ↔ Indistinguishable Q Y' Y := by
  exact Kallenberg.Internal.BrownianCalculus.isSemimartingaleIntegrand_and_isSemimartingaleIntegral_completed_of_continuous hZ hZc hX hXc hVp hV

/-- [kallenberg2021], Proposition 19.21 (iii), for `V` in `L_P(M)`, with no completeness: `Z`, `M`,
`I = V · M`, `C = [M, Z]` and `D = [I, Z]` are continuous for every `ω`, `V` is progressive for `𝓕`,
and `I` is adapted to `𝓕`. Then `C` and `D` are adapted to `𝓕` as well. -/
theorem isStochasticIntegral_girsanovTransform_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    {M V I C D : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hV : IsStronglyProgressive 𝓕 V)
    (hI : IsStochasticIntegral (𝓕.completed P) P.completion M V I) (hIa : Adapted 𝓕 I) (hIc : ∀ ω, Continuous fun t ↦ I t ω)
    (hC : IsCovariation 𝓕 P M Z C) (hCc : ∀ ω, Continuous fun t ↦ C t ω)
    (hD : IsCovariation 𝓕 P I Z D) (hDc : ∀ ω, Continuous fun t ↦ D t ω) :
    IsStochasticIntegral (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V (girsanovTransform I Z D) := by
  exact Kallenberg.Internal.BrownianCalculus.isStochasticIntegral_girsanovTransform_of_continuous hZ hZc hM hMc hV hI hIa hIc hC hCc hD hDc

/-- [kallenberg2021], Proposition 19.21 (iii), "whenever either side exists", with no completeness:
`Z`, `M` and `C = [M, Z]` are continuous for every `ω`. Here `Y = V · M` and `D = [Y, Z]` are
computed for `Q`. -/
theorem isStochasticIntegral_girsanovTransform_of_isSemimartingaleIntegrand_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) {M C : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) (hC : IsCovariation 𝓕 P M Z C) (hCc : ∀ ω, Continuous fun t ↦ C t ω)
    (V : ℝ≥0 → Ω → ℝ) :
    (IsSemimartingaleIntegrand (𝓕.completed Q) Q.completion M V ↔
      IsMartingaleIntegrand (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V) ∧
      (IsSemimartingaleIntegrand (𝓕.completed Q) Q.completion M V → ∀ Y D : ℝ≥0 → Ω → ℝ,
        IsSemimartingaleIntegral (𝓕.completed Q) Q.completion M V Y →
          IsSemimartingaleCovariation (𝓕.completed Q) Q.completion Y Z D →
            IsStochasticIntegral (𝓕.completed Q) Q.completion (girsanovTransform M Z C) V (girsanovTransform Y Z D)) := by
  exact Kallenberg.Internal.BrownianCalculus.isStochasticIntegral_girsanovTransform_of_isSemimartingaleIntegrand_of_continuous hZ hZc hM hMc hC hCc V

/-- [kallenberg2021], after Proposition 19.21, with no completeness: `Z`, the `𝓕`-Brownian motion
`B` for `P` and the covariations `C i = [B^i, Z]` are continuous, and the `C i` have locally finite
variation, for every `ω`. Then `B̃` is an `𝓕`-Brownian motion for `Q`, on the whole of `[0, ∞)`.
This covers a Brownian motion with constant drift: for `Z_t = exp (b · B_t - |b|² t / 2)`,
`B̃_t = B_t - b t`. -/
theorem isFiltrationBrownianVec_girsanovTransform_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z) (hZc : ∀ ω, Continuous fun t ↦ Z t ω) {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsFiltrationBrownianVec 𝓕 P B) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    {C : Fin d → ℝ≥0 → Ω → ℝ} (hC : ∀ i, IsCovariation 𝓕 P (fun t ω ↦ B t ω i) Z (C i)) (hCc : ∀ i ω, Continuous fun t ↦ C i t ω)
    (hCv : ∀ i ω, LocallyBoundedVariationOn (fun t ↦ C i t ω) Set.univ) :
    IsFiltrationBrownianVec 𝓕 Q fun t ω ↦ WithLp.toLp 2 fun i ↦ girsanovTransform (fun t ω ↦ B t ω i) Z (C i) t ω := by
  exact Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianVec_girsanovTransform_of_continuous hZ hZc hB hBc hC hCc hCv

end Girsanov

end Kallenberg

