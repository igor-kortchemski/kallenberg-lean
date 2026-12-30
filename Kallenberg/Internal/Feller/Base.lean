/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Feller.DefinitionsSemigroup

/-! # Feller processes: shared lemmas

This file imports the definitions used by every module. The shared lemmas are in the other files of
`Kallenberg/Feller/Helpers/`, one for each topic:

* `ZeroAtInfty`: functions in `C₀(S)` and their extension to `S ∪ {∞}`;
* `BoundedMeasurable`: bounded measurable functions with the supremum norm;
* `ExpSemigroup`: the semigroup `e^{t c (K - 1)}` of a bounded operator `K`, as a series;
* `UniformKilling`: the semigroup `e^{-ct} T_t`;
* `Contraction`: strong convergence of contractions;
* `DissipativeInverse`: closure of a dissipative operator `A`, and inverse of `lam - A`;
* `YosidaApproximation`: the semigroup built from the Yosida approximations of an operator;
* `SmoothCompactSupport`: products and cutoff functions in the space `Ĉ^∞`;
* `TaylorPolynomial`: the second-order Taylor polynomial of a smooth function;
* `GoodPath`: càdlàg paths, and those which jump only when a given path jumps;
* `DynkinPath`: the Dynkin process along one path;
* `LevyProcess`: first properties of a Lévy process, and multiples of a Lévy triple;
* `LevyOperator`: bounds and cutoff approximation for the operator of a Lévy triple. -/
