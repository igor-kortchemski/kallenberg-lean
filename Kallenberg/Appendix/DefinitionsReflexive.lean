/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual

/-! # Definition: reflexive normed spaces

[kallenberg2021], A3.5. -/

@[expose] public section

universe u v

/-! ### Definition: reflexive spaces -/

/-- [kallenberg2021], before Lemma A3.5. Reflexivity means surjectivity of the
canonical evaluation map `T : X → X**`, `(T x) f = f x`. For a normed space
over `ℝ` or `ℂ`, this map is a linear isometry, hence an isometric isomorphism
when surjective. `Module.IsReflexive` uses the algebraic dual. -/
def NormedSpace.IsReflexive (𝕜 X : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)
