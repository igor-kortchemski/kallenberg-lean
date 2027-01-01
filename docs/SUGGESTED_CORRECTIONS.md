# Suggested corrections to O. Kallenberg, *Foundations of Modern Probability* (3rd edition, 2021)

These suggestions came up during the Lean formalization of the book, with the help of AI agents. Those marked "Checked in Lean" name the relevant theorem; the others have not been checked formally. Page numbers are those of the printed book. This list is not affiliated with the author or the publisher of the book.

The same list as a [PDF](SUGGESTED_CORRECTIONS.pdf).

520 suggestions: 172 on statements and definitions, 176 on proofs, 89 on exercises, and 83 misprints and references.

## Statements and definitions

### Lemma 1.14 (p. 18)

Assume in addition that $`S`$ is nonempty. Otherwise take $`\Omega=S=\emptyset`$ and let $`T`$ consist of one point: then (i) holds trivially, but there is no mapping $`h:T\to S`$, so (ii) fails.

**Checked in Lean:** [`Kallenberg.not_measurableFactorizationWithoutNonempty`](../Kallenberg/Counterexamples/Measure.lean).

### Corollary 1.17, decreasing case (p. 19)

Require $`\mu_N(S) \lt \infty`$ for some $`N`$. In the proof discard the preceding terms and reindex so that $`\mu_1(S) \lt \infty`$. Otherwise tail counting measures on the nonnegative integers give a setwise limit vanishing on singletons and infinite on the whole space. The increasing case is unchanged.

**Checked in Lean:** [`Kallenberg.not_setwiseLimitOfAntitoneMeasuresIsMeasure`](../Kallenberg/Counterexamples/Measure.lean).

### Lemma 1.30 (ii) (p. 26)

Assume that the invariant measure $`\lambda`$ is $`\sigma`$-finite (or, more generally, s-finite), as needed for the use of Fubini's theorem. For a counterexample without this assumption, let $`\lambda`$ be the sum of the one-dimensional Lebesgue measures on all horizontal and all vertical lines in $`\mathbf R^2`$, which is invariant, and let $`f`$ and $`g`$ be the indicator functions of $`\{0\}\times[0,1]`$ and $`[0,1]\times\{0\}`$. Then $`\mu*\nu`$ is Lebesgue measure on the unit square, but both integrals for $`(f*g)(s)`$ vanish for every $`s`$, since the integrands differ from 0 in at most one point.

**Checked in Lean:** [`Kallenberg.not_convWithDensityWithoutSFinite`](../Kallenberg/Counterexamples/Measure.lean).

### Introduction to Theorem 2.6 (p. 37)

In the introduction to Theorem 2.6 replace rotation invariance by rigid-motion invariance in the characterization of Lebesgue measure. A point mass at the origin is invariant under every linear rotation.

### Definition of signed measure preceding Theorem 2.8 and proof of Theorem 2.23 (ii) (pp. 38, 49)

In the signed-measure definition require the disjoint union to be bounded. In Theorem 2.23 (ii) first use bounded $`B`$ and extend the positive-measure inequalities by exhaustion.

### Lemma 2.20 (iii) (pp. 46, 47)

The sum over $`\nu\le\mu`$ on the right must count multiplicities: for $`\mu=\sum_{i\in I}\delta_{\sigma_i}`$, it should be read as the sum of $`f(\sum_{i\in J}\delta_{\sigma_i})`$ over all finite subsets $`J\subset I`$, that is, each distinct $`\nu\le\mu`$ is counted $`\prod_x\binom{\mu\{x\}}{\nu\{x\}}`$ times, with $`x`$ ranging over the atoms of $`\mu`$. If each distinct $`\nu`$ is counted once, the formula fails for $`\mu=2\delta_x`$ and $`f(\nu)=1\{\nu=\delta_x\}`$, where the left side is 2 and the right side is 1. For simple $`\mu`$ the two readings agree.

**Checked in Lean:** [`Kallenberg.exists_not_factorialGeneratingIdentityWithoutMultiplicity`](../Kallenberg/Measure/Definitions.lean).

### Lemma 2.20, equivalence involving (iii) and opening paragraph of the proof (p. 46)

In Lemma 2.20 require symmetry of the candidate factorial measures for characterization by (iii). The counting-map tests determine only their symmetrizations.

**Checked in Lean:** [`MeasureTheory.Measure.eq_factorialOfAtoms_of_generating_identity`](../Kallenberg/Measure/Definitions.lean).

### Lemma 3.2 (pp. 57, 58)

In (vi), $`\mathcal M_S`$ should be $`\mathcal M_T`$: the measure argument of $`h`$ is a measure on $`T`$. In (iv), the kernels $`\mu_n`$ should be mutually singular in the sense that they are supported by disjoint measurable sets $`B_n\subset S\times T`$, as the proof uses; on general measurable spaces it is not enough that the measures $`\mu_n(s,\cdot)`$ are mutually singular for each $`s`$.

**Checked in Lean:** [`ProbabilityTheory.Kernel.IsUniformlySigmaFinite.isJointlySigmaFinite_and_exists_normalizing_density`](../Kallenberg/Kernel/Disintegration.lean), [`ProbabilityTheory.Kernel.isJointlySigmaFinite_iff_exists_sum_disjoint_carriers`](../Kallenberg/Kernel/Disintegration.lean).

### Lemma 3.3 (pp. 58, 59)

(iii)–(iv): associativity of ordinary composition needs composable kernels. For the fully dependent kernels $`\mu: S\to T`$, $`\nu: S\times T\to U`$, $`\rho: S\times T\times U\to V`$, the composition $`\mu\nu`$ forgets the $`T`$-coordinate, so $`(\mu\nu)\rho`$ is not defined as printed: retain $`T`$ until the final projection. In the first hat identity, use the fibrewise lift $`(s,t)\mapsto\delta_t\otimes\nu_{s,t}`$, or project away the retained $`S`$-coordinate explicitly. (Associativity of the dependent product $`\mu\otimes\nu\otimes\rho`$ is correct.) Minor: in the proof of the final hat identity, the appeal to (ii) should be to (iii).

**Checked in Lean:** [`ProbabilityTheory.Kernel.compProd_assoc_and_snd`](../Kallenberg/Kernel/Disintegration.lean), [`ProbabilityTheory.Kernel.snd_compProd_lift_eq_compProd_and_map_prodAssoc`](../Kallenberg/Kernel/Disintegration.lean).

### Theorem 3.4 (pp. 60, 61)

(iii): a kernel whose rows are all probability measures requires $`T`$ nonempty (unless $`S`$ is empty). With $`S`$ a singleton, $`T`$ empty and $`\rho=0`$, the hypotheses hold but no such kernel exists. Assume $`T\ne\emptyset`$, or ask for probability rows only almost everywhere.

**Checked in Lean:** [`MeasureTheory.Measure.exists_isMarkovKernel_fst_compProd_eq`](../Kallenberg/Kernel/Disintegration.lean).

### Corollary 3.6 (p. 61)

In Corollary 3.6, assume in addition that both $`\nu`$ and $`\rho`$ are s-finite kernels. Without this, a disintegration kernel $`\mu`$ need not exist.

**Checked in Lean:** [`Kallenberg.exists_isFiniteKernel_base_not_exists_disintegration`](../Kallenberg/Counterexamples/Disintegration.lean), [`Kallenberg.exists_isFiniteKernel_joint_not_exists_disintegration`](../Kallenberg/Counterexamples/Disintegration.lean).

### Lemma 3.11 (i), statement and proof; Theorem 3.12 (iv) (pp. 68, 69, 70)

In Lemma 3.11 (i), the singularity clause ($`\varphi_s\perp\varphi_{s^{\prime}}`$ for $`s\not\sim s^{\prime}`$) needs further hypotheses: the proof’s appeal to Theorem A1.2 (i) requires $`G`$ to be a Borel space, which a measurable group in the book’s sense need not be. Counterexample with $`S=\mathbb R`$: let $`G`$ be the kernel of a $`\mathbb Q`$-linear map of $`\mathbb R`$ onto $`\mathbb Q`$, with the trace of the Borel $`\sigma`$-field, acting on $`\mathbb R`$ by translation; $`G`$ has full outer measure, so the trace of Lebesgue measure is a Haar measure on $`G`$, and with a Gaussian normalizing function every $`\varphi_s`$ equals Lebesgue measure, although distinct cosets of $`G`$ are distinct orbits. Without separation on $`S`$ the clause fails even for the trivial group (two points with the trivial $`\sigma`$-field; checked in Lean). It holds when $`G`$ and $`S`$ are standard Borel (checked in Lean). For Theorem 3.12 (iv), assume that the $`\sigma`$-field of $`S`$ is countably generated, as it is for a Borel space. Without such a hypothesis, let the trivial group with unit Haar mass act on an uncountable space $`S`$ with the countable/co-countable $`\sigma`$-field, take $`g=1`$, and let $`\nu`$ assign mass zero to countable sets and one to their complements. Then $`\nu`$ is ergodic and extreme, but its mixing probability $`\mu`$ gives mass zero to every singleton and is not degenerate. Under the countable-generation hypothesis, $`\nu`$ is ergodic iff $`\mu=0`$ or $`\mu=c\,\delta_m`$ for some $`m\in\varphi(S)`$ and $`0 \lt c\le\infty`$. Taking extremality to require $`\nu\ne0`$ and each invariant summand to be a finite nonnegative multiple of $`\nu`$, the measure $`\nu`$ is extreme iff $`\mu=c\,\delta_m`$ for some $`m\in\varphi(S)`$ and $`0 \lt c \lt \infty`$. These assertions on Theorem 3.12 (iv) and the counterexample have been checked in Lean.

**Checked in Lean:** [`Kallenberg.not_orbitKernelMutuallySingularWithoutSeparation`](../Kallenberg/Counterexamples/Invariance.lean), [`MeasureTheory.Measure.IsNormalizing.orbitKernel_mutuallySingular`](../Kallenberg/Invariance/Groups.lean), [`Kallenberg.exists_mix_isErgodicOnInvariantSets_isExtremeInvariantRay_not_finiteDegenerate`](../Kallenberg/Counterexamples/OrbitMixtures.lean), [`Kallenberg.isErgodicOnInvariantSets_mix_iff`](../Kallenberg/Invariance/ErgodicMixtures.lean), [`Kallenberg.isExtremeInvariantRay_mix_iff`](../Kallenberg/Invariance/ErgodicMixtures.lean).

### Lemma 3.13, (i) $`\Rightarrow`$ (ii) (p. 70)

For the implication (i) $`\Rightarrow`$ (ii), assume in addition that the kernel $`\mu`$ is s-finite, or that the measure $`\rho=\nu\otimes\mu`$ is $`\sigma`$-finite. Without such a hypothesis the implication can fail, already for a group of two elements (counterexample checked in Lean). The implication (ii) $`\Rightarrow`$ (i) is true as stated.

**Checked in Lean:** [`Kallenberg.exists_isSectionProduct_smulInvariantMeasure_not_ae_equivariant`](../Kallenberg/Invariance/InvariantKernelProducts.lean).

### Corollary 3.15 (iv) (p. 72)

(iv) fails unless the chosen invariant kernel $`\nu`$ (called $`\nu^{\prime}`$ in the proof) is $`\sigma`$-finite. On one-point spaces $`G`$, $`S`$, $`T`$, take $`\lambda`$ and $`\rho`$ to be unit masses and $`\nu`$ the infinite point mass: $`\nu`$ is invariant and $`\lambda\otimes\nu`$ has the same null sets as the marginal of $`\rho`$, but no kernel $`\mu`$ gives $`\lambda\otimes\nu\otimes\mu=\rho`$, since every such product has mass $`0`$ or $`\infty`$. Require $`\nu`$ to be $`\sigma`$-finite in (iv); the corrected statement holds (checked in Lean).

**Checked in Lean:** [`Kallenberg.not_repeatedInvariantDisintegrationForArbitraryKernel`](../Kallenberg/Invariance/Disintegration.lean), [`ProbabilityTheory.Kernel.IsJointlySigmaFinite.exists_isEquivariant_eq_compProd_compProd_of_equivalent_fst`](../Kallenberg/Invariance/Disintegration.lean), [`ProbabilityTheory.Kernel.IsJointlySigmaFinite.isSFiniteKernel_of_isEquivariant`](../Kallenberg/Invariance/EquivariantKernels.lean).

### Lemma 3.18 (ii), its discrete variant and proof (pp. 74, 75)

Define $`I_h=[0,h)^d`$ and let $`e_i`$ be the $`i`$th coordinate unit vector. Use half-open cubes $`I_{mj}=2^{-m}[j-\mathbf1,j)`$ coordinatewise. For sufficiency of the discrete criterion, move each cell’s mass to its lower grid corner and bound the convolution error using translation continuity in $`L^1`$.

### Theorem 3.19 (pp. 75, 76)

The theorem is stated for locally finite measures, but local invariance is defined through uniformly bounded dilates, i.e. for finite measures, and the total-variation conditions can fail beyond them: for $`d\mu=e^x\,dx`$ the dilate by $`t \gt 0`$ has density $`t^{-1}e^{y/t}`$, and its shift by any $`a\ne0`$ differs from it by infinite total variation. State it for finite $`\mu`$ and $`\mu^{\prime}`$, unless a localized definition is introduced.

**Checked in Lean:** [`Kallenberg.not_strictLocalInvarianceIffAbsolutelyContinuousForLocallyFinite`](../Kallenberg/Counterexamples/Invariance.lean), [`Kallenberg.not_localInvarianceOfAbsolutelyContinuousForLocallyFinite`](../Kallenberg/Counterexamples/Invariance.lean), [`MeasureTheory.Measure.isStrictlyLocallyInvariant_iff_absolutelyContinuous`](../Kallenberg/Invariance/Asymptotic.lean), [`MeasureTheory.Measure.IsLocallyInvariant.of_absolutelyContinuous`](../Kallenberg/Invariance/Asymptotic.lean).

### Definition of independent families, preceding Lemma 4.6 (p. 87)

The families $`\mathcal C_t`$ are said to be independent if independence holds between the events $`A_t`$ for any $`A_t\in\mathcal C_t`$, $`t\in T`$. Replace this by: for any distinct indices $`t_1,\dots,t_n\in T`$ and any $`A_{t_k}\in\mathcal C_{t_k}`$, $`k\le n`$, relation (7) holds. As printed, the condition is vacuous as soon as one $`\mathcal C_t`$ is empty, and then says nothing about the other families.

### Remark preceding Lemma 4.9 (p. 88)

For a random element of a general space, the equivalence between being a.s. constant and having a degenerate law requires that singletons be measurable. For a counterexample without this assumption, let $`\Omega=S=\{1,2\}`$ with $`P\{1\}=P\{2\}=\frac12`$, give $`S`$ the trivial $`\sigma`$-field $`\{\emptyset,S\}`$, and let $`\xi`$ be the identity map: its distribution equals $`\delta_1=\delta_2`$, but $`\xi`$ is not a.s. constant. Lemma 4.9, which concerns real random variables, is not affected.

### Product formula following Lemma 4.11 (p. 89)

For $`E\prod_k\xi_k=\prod_k E\xi_k`$, replace 'whenever the expressions on the right exist' by 'whenever all the $`\xi_k`$ are integrable or all are nonnegative'. It is not enough that the right side exists in the extended sense. Let $`\xi_1`$ equal $`2`$ or $`-1`$ with probabilities $`\frac23`$ and $`\frac13`$, and let $`\xi_2`$ be independent of $`\xi_1`$ with $`P\{\xi_2=2^n\}=2^{-n}`$, $`n\ge1`$. Then $`E\xi_1=1`$ and $`E\xi_2=\infty`$, so the right side is $`\infty`$, but the positive and negative parts of $`\xi_1\xi_2`$ both have infinite expectation. The formula for the variance is not affected.

### Definition of $`F(x,y]`$ and of non-negative increments, preceding Theorem 4.25 (pp. 96, 97, 99)

In the definition of the sign $`s(u)=(-1)^p`$, replace $`p=\sum_k1\{u_k=y_k\}`$ by $`p=\sum_k1\{u_k=x_k\}`$. With the printed sign, the formula $`\mu(x,y]=\sum_us(u)F(u)`$ and Theorem 4.25 are false in every odd dimension: for $`d=1`$ it gives $`F(x,y]=F(x)-F(y)`$, so the distribution function $`F=1_{[0,\infty)}`$ of $`\delta_0`$ has $`F(-1,0]=-1 \lt 0`$. Corollary 4.26 is true with either sign, since the two differ by the factor $`(-1)^d`$.

**Checked in Lean:** [`Kallenberg.not_forall_distribution_function_iff_boxIncrement_nonpos_fin_one`](../Kallenberg/Process/LawsAndPaths.lean), [`Kallenberg.distribution_function_iff`](../Kallenberg/Process/LawsAndPaths.lean).

### Displayed inequality for $`L^p`$-bounded variables, preceding Lemma 5.10 (p. 106)

In $`E(|\xi_t|;|\xi_t| \gt r)\le r^{-p+1}E|\xi_t|^p`$, replace the condition $`r,p \gt 0`$ by $`r \gt 0`$, $`p\ge1`$. For $`p \lt 1`$ the inequality may fail: if $`\xi_t=2`$, $`r=1`$ and $`p=\frac12`$, the left side is $`2`$ and the right side is $`\sqrt2`$. The application, where $`p \gt 1`$, is not affected.

### Lemma 5.11 (ii) (p. 107)

Assume in addition that $`E\xi_n \lt \infty`$ for every $`n`$. Otherwise the implication from left to right fails: let $`P\{\xi_1=2^k\}=2^{-k}`$ for $`k\ge1`$, let $`\xi_n=0`$ for $`n\ge2`$, and let $`\xi=0`$. Then $`\xi_n\to\xi`$ in distribution and $`E\xi_n\to E\xi=0`$, but $`E\xi_1=\infty`$, so the $`\xi_n`$ are not uniformly integrable.

**Checked in Lean:** [`Kallenberg.not_meanConvergenceIffUniformTailsWithoutIntegrability`](../Kallenberg/LimitTheorems/Convergence.lean), [`Kallenberg.mean_convergence_iff_uniform_tails`](../Kallenberg/LimitTheorems/Convergence.lean).

### Proposition 5.32 and Corollary 5.33 (pp. 120, 121)

Replace 'complete metric space' by 'separable, complete metric space' in both statements. For a counterexample without separability, let $`S`$ be a discrete space of cardinality greater than that of the continuum, let $`U=S\times S`$ with the product $`\sigma`$-field, and put $`f_n((x,y),\mu)=x`$ for odd $`n`$ and $`=y`$ for even $`n`$. For $`\xi\equiv(x,y)`$ the sequence $`f_n(\xi,\mu)`$ converges in probability iff $`x=y`$, so a measurable set $`A`$ as in Proposition 5.32 would make $`\{(x,y);\,\delta_{(x,y)}\in A\}`$, the diagonal of $`S\times S`$, a measurable set, which it is not for a space of this cardinality. The same functions, regarded as non-random processes on $`T=U`$, contradict Corollary 5.33.

**Checked in Lean:** [`Kallenberg.representationOfLimits`](../Kallenberg/LimitTheorems/StrongLaws.lean), [`Kallenberg.strickerYor`](../Kallenberg/LimitTheorems/StrongLaws.lean).

### Proposition 5.32, statement (pp. 120, 121)

Replace 'a function $`f:U\times A\to S`$' by 'a measurable function $`f:U\times A\to S`$'. The measurability is part of what is proved, and it is used in the proof of Corollary 5.33.

**Checked in Lean:** [`Kallenberg.representationOfLimits`](../Kallenberg/LimitTheorems/StrongLaws.lean).

### Lemma 6.4 (i), and proof of Theorem 6.3, last paragraph (p. 128)

Replace $`k\in\mathbf Z_+^d`$ by $`k\in\mathbf Z^d`$ in both places. For $`d\ge2`$ the frequencies in $`\mathbf Z_+^d`$ are not sufficient: for $`d=2`$, the function $`f(x)=\cos(x_1-x_2)`$ is orthogonal in $`L^2([0,2\pi]^2)`$ to $`\cos kx`$ and $`\sin kx`$ for every $`k\in\mathbf Z_+^2`$, while the mean of $`f^2`$ is $`\frac12`$, so $`f`$ is not a uniform limit of their linear combinations. Part (ii) of the lemma is correct as printed.

**Checked in Lean:** [`Kallenberg.not_uniformApproximationNonnegFrequencies`](../Kallenberg/LimitTheorems/CharacteristicFunctions.lean), [`Kallenberg.uniform_approximation_integer_frequencies`](../Kallenberg/LimitTheorems/CharacteristicFunctions.lean).

### Lemma 6.6 and Theorem 6.13 (pp. 130, 135)

In both statements, assume that the variables $`\xi_{nj}`$ are independent in $`j`$ for each $`n`$. In Lemma 6.6 this is part of the definition of a null array, and it does not follow from conditions on the individual distributions. If each row consists of two copies of the same variable $`\eta/n`$, where $`P\{\eta=0\}=P\{\eta=1\}=\frac12`$, the conditions on the transforms hold but the two entries in each row are dependent. In Theorem 6.13, let $`\xi_{nj}=n^{-1/2}\zeta`$ for $`j\le n`$, with $`\zeta`$ as in the theorem. Then $`\sum_j\mathrm{Var}(\xi_{nj})=1`$ and (ii) holds, but $`\sum_j\xi_{nj}=n^{1/2}\zeta`$ does not converge in distribution.

**Checked in Lean:** [`Kallenberg.not_isNullArrayIffCharFunTendstoWithoutIndependence`](../Kallenberg/LimitTheorems/NullArrays.lean), [`Kallenberg.not_lindebergFellerWithoutIndependence`](../Kallenberg/LimitTheorems/NullArrays.lean), [`Kallenberg.isNullArray_iff_tendsto_iSup_norm_one_sub_charFun`](../Kallenberg/LimitTheorems/NullArrays.lean), [`Kallenberg.lindeberg_feller`](../Kallenberg/LimitTheorems/NullArrays.lean).

### Theorem 6.17 (pp. 138, 139)

For $`1 \lt p \lt 2`$, add the condition $`E\xi=0`$ to $`r^pP\{|\xi| \gt r\}\to0`$. As printed, the condition is satisfied by the constant $`\xi=1`$, for which $`n^{-1/p}S_n=n^{1-1/p}\to\infty`$. The proof derives the condition $`E\xi=0`$ and then assumes it; the cases $`p \lt 1`$ and $`p=1`$ are correct as printed.

**Checked in Lean:** [`Kallenberg.not_weakLawGtOneWithoutMeanZero`](../Kallenberg/LimitTheorems/Attraction.lean), [`Kallenberg.weakLaw_gt_one_iff`](../Kallenberg/LimitTheorems/Attraction.lean).

### Lemma 7.1 (iii), proofs of (i) $`\Rightarrow`$ (iii) and (ii) $`\Rightarrow`$ (iii), and definition of associated compound Poisson vectors preceding Proposition 7.2 (pp. 147, 148)

Use the continuous logarithm vanishing at zero. In (ii) $`\Rightarrow`$ (iii) replace $`f(x)=ix`$ by $`f(x)=iu\cdot x`$. For the associated vector take characteristic measure $`\mu`$ restricted to $`\mathbb R^d\setminus\{0\}`$, admitting zero intensity separately for the law concentrated at zero. Replace $`\tilde\xi_{ij}`$ by $`\tilde\xi_{nj}`$.

### Definition of $`a^h`$ in the positive case, preceding Theorem 7.7 (pp. 151, 152)

Replace $`a^h=a+\int_{x\le h}x\,\nu(dx)`$ by $`a^h=a+\int_{|x|\le h}x\,\nu(dx)`$. If $`x\le h`$ is read componentwise, Theorem 7.7 (iii) fails: for $`d=2`$ and $`h=1`$, let $`a_n=a=0`$, $`\nu=\delta_{(1,1)}`$ and $`\nu_n=\delta_{(1+1/n,1)}`$. Then $`\xi_n\to\xi`$ in distribution and $`\nu\{|x|=1\}=0`$, but $`a_n^h=0`$ for all $`n`$, whereas $`a^h=(1,1)`$.

**Checked in Lean:** [`Kallenberg.not_tendstoIffOrthantCharacteristicsComponentwiseCutoff`](../Kallenberg/InfinitelyDivisible/LevyKhinchin.lean), [`Kallenberg.tendsto_iff_orthantCharacteristics`](../Kallenberg/InfinitelyDivisible/LevyKhinchin.lean).

### Theorem 7.15, statement and proof (pp. 157, 158, 159)

In the definition of $`\alpha^\pm`$, the supremum of the empty set is taken to be $`0`$. In (i) and (ii), restrict $`\mu_{nj}`$ and $`\eta_n`$ to the complement of $`0`$. In (8), extend $`f`$ by $`f(0)=0`$, and restrict $`\mu_{nj}\circ f^{-1}`$ and $`\nu\circ f^{-1}`$ to $`(0,\infty)`$ when used as characteristic measures. The equivalence of (8) with (9) and (10) follows from Proposition 7.2 (i) and Theorem 7.7 (iii). In both arguments for convergence of the extremes, the positive thresholds suffice since $`P\{\alpha_n^\pm \lt -\varepsilon\}\le P\{\lvert\xi_{n1}\rvert \gt \varepsilon\}\to0`$ for every $`\varepsilon \gt 0`$, by nullness.

### Theorem 8.13 (p. 173)

The equivalence is false as stated. Let $`X,Y`$ be independent with $`P\{X=\pm1\}=P\{Y=\pm1\}=\frac12`$, put $`Z=XY`$, and let $`\mathcal F,\mathcal G,\mathcal H`$ be generated by $`X,Z,Y`$, respectively: then $`F,G,H`$ are spanned by $`X,Z,Y`$ and are mutually orthogonal, so $`F\perp_GH`$, but $`P(X=Y=1\,|\,Z=1)=\frac12`$ while $`P(X=1\,|\,Z=1)\,P(Y=1\,|\,Z=1)=\frac14`$. The proof identifies $`L^2_0(\mathcal F\vee\mathcal G)`$ with $`F\vee G`$, which is in general smaller. A correct version is that $`\mathcal F`$ and $`\mathcal H`$ are conditionally independent given $`\mathcal G`$ iff $`L^2_0(\mathcal F\vee\mathcal G)\ominus G\perp L^2_0(\mathcal H\vee\mathcal G)\ominus G`$; the printed equivalence holds when $`\mathcal G\subset\mathcal F`$ or $`\mathcal G\subset\mathcal H`$.

**Checked in Lean:** [`Kallenberg.not_condIndepFieldIffCondOrthogonalWithoutSup`](../Kallenberg/Conditioning/Basic.lean), [`Kallenberg.condIndepField_iff_condOrthogonal`](../Kallenberg/Conditioning/Basic.lean), [`Kallenberg.condIndepField_iff_sup_right`](../Kallenberg/Conditioning/Basic.lean).

### Theorem 8.15 and the construction preceding it (pp. 174, 175)

The random probability measures $`P_{\mathcal F}`$, $`(P_{\mathcal F})_{\mathcal G}`$, etc. on $`(\Omega,\mathcal H)`$ need not exist, even when $`\mathcal F,\mathcal G,\mathcal H`$ are Borel generated. For example, let $`\Omega\subset[0,1]^2`$ be the graph of a function on $`[0,1]`$ that meets every Borel set of positive Lebesgue measure $`\lambda^2`$ (such a function exists by transfinite induction), put $`P(B\cap\Omega)=\lambda^2B`$ for Borel sets $`B`$, and let $`\xi,\eta`$ be the coordinate maps, $`\mathcal F=\sigma(\xi)`$ and $`\mathcal H=\sigma(\xi,\eta)`$. A version of $`P_{\mathcal F}`$ consisting of measures on $`(\Omega,\mathcal H)`$ would a.s. be carried by a set $`\{\xi=x\}`$, which is a single point, and would also make $`\eta`$ uniformly distributed, which is impossible. With $`\mathcal H=\sigma(\zeta)`$, the theorem should be stated for the conditional distributions of $`\zeta`$ on its range space $`U`$, or equivalently for the conditional probabilities of the individual events $`\{\zeta\in B\}`$.

**Checked in Lean:** [`Kallenberg.exists_isIteratedCondDistrib`](../Kallenberg/Conditioning/Iterated.lean), [`ProbabilityTheory.IsIteratedCondDistrib.ae_eq_condDistrib`](../Kallenberg/Conditioning/Iterated.lean), [`ProbabilityTheory.IsIteratedCondDistrib.condDistrib_ae_eq_snd_compProd`](../Kallenberg/Conditioning/Iterated.lean), [`ProbabilityTheory.IsIteratedCondDistrib.ae_eq_condProb`](../Kallenberg/Conditioning/Iterated.lean).

### Lemma 9.1 (v), Theorem 9.22 and Corollary 9.23 (pp. 186, 187, 198, 199)

Restrict Lemma 9.1 (v) to $`t\in T`$, or distinguish the stopped field at an adjoined supremum from the generated terminal field: the former is the ambient field when $`\sup T\notin T`$. In Theorem 9.22 and Corollary 9.23 replace “unbounded” by “having no largest element”.

### Corollary 10.18 (p. 219)

Assume in addition that $`\tau \gt 0`$ a.s. For $`\tau\equiv0`$, the process $`X_t=1\{\tau\le t\}`$ is identically 1 and, since compensators start at 0, its compensator is $`A\equiv0`$. Thus $`A`$ is continuous, although $`\tau`$ is not totally inaccessible, which contradicts (iii), and $`D=\emptyset`$, although $`\tau`$ is accessible, which contradicts (iv). The identity $`A=X`$ in the proof of (i) also fails in this example.

**Checked in Lean:** [`Kallenberg.compensator_zero_time_counterexample`](../Kallenberg/Compensator/JumpDecomposition.lean), [`Kallenberg.isTotallyInaccessibleTime_iff_compensator`](../Kallenberg/Compensator/JumpDecomposition.lean), [`Kallenberg.isAccessibleTime_restrictTime_compensator`](../Kallenberg/Compensator/JumpDecomposition.lean).

### Proposition 10.20 (pp. 220, 221)

Proposition 10.20: inequality (4) must be understood as holding for all $`t`$ simultaneously, outside one null set. It is not enough that it holds almost surely for each fixed $`t`$.

### Lemma 10.22 (i) (p. 222)

Lemma 10.22 (i): the weighted measure $`V\cdot\xi`$ need not be locally finite, hence need not be a random measure. Example: $`\xi`$ Lebesgue measure and $`V(t)=1/t`$ give infinite mass to every $`(0,t]`$. The statement holds if $`V\cdot\xi`$ is assumed finite on bounded sets.

**Checked in Lean:** [`Kallenberg.exists_weightedMeasure_eq_top`](../Kallenberg/Compensator/RandomMeasures.lean), [`Kallenberg.isPredictableMeasure_weightedMeasure`](../Kallenberg/Compensator/RandomMeasures.lean), [`Kallenberg.measurable_predictable_weightedMeasure`](../Kallenberg/Compensator/RandomMeasures.lean).

### Theorem 10.24, statement and proof of (i)–(ii) (pp. 223, 224)

The random measure $`\zeta`$ need not satisfy (5) with $`\mu`$ replaced by $`\zeta`$, since it may have total mass less than 1. In the denominator, replace $`\mu([r,\infty]\times S)`$ by $`1-\zeta((0,r)\times S)=Z_{r-}`$. The defining relation is thus $`d\eta=Z_-^{-1}d\zeta`$ on $`(0,\tau]`$, in agreement with (i). The references to (5) in the proof are to be understood accordingly. For example, let $`\tau`$ be 1 or 2 with probability $`\frac12`$ each, with the induced filtration and $`S`$ a single point. On $`\{\tau=1\}`$ the measure $`\eta`$ has mass $`\frac12`$ at time 1 and no other mass, and $`\zeta`$ has the same mass, whereas (5) read literally would give the ratio 1.

**Checked in Lean:** [`Kallenberg.exists_not_literal_discounted_compensator`](../Kallenberg/Compensator/Discounted.lean).

### Formula (7), Proposition 10.25 and its proof (pp. 224, 225, 226)

The process $`V`$ is defined on $`\mathbf R_+\times S`$, while $`\tau`$ may be infinite. Either assume $`\tau \lt \infty`$ a.s., or count the jump in (7) only for $`\tau \lt \infty`$, replace $`U_{\tau,\chi}`$ in (ii) by $`U_{\tau,\chi}1\{\tau \lt \infty\}`$, and replace $`V_{\tau,\chi}`$ in (i) and (ii) by $`V_{\tau,\chi}1\{\tau \lt \infty\}-Z_\infty^{-1}(\zeta V)1\{\tau=\infty\}`$. In the proof, on $`\{\tau=\infty\}`$ let $`t\to\infty`$ in $`\int_0^{t+}U\,d\eta=Z_t^{-1}\int_0^{t+}V\,d\zeta`$, using $`Z_\infty \gt 0`$ there. The convention $`V_{\infty,\chi}=0`$ is insufficient. Let $`\tau`$ be 1 or $`\infty`$ with probability $`\frac12`$ each, with the induced filtration, $`S`$ a single point, and $`V\equiv1`$. Then $`\eta=\zeta=\frac12\delta_1`$ and $`U_1=2`$, so $`M_\infty`$ equals $`1`$ on $`\{\tau=1\}`$ but $`-1`$ on $`\{\tau=\infty\}`$, and $`EV_{\tau,\chi}`$ would be $`\frac12`$ rather than 0.

**Checked in Lean:** [`Kallenberg.exists_fundamentalProcess_not_tendsto_indicator`](../Kallenberg/Compensator/Discounted.lean).

### Theorem 11.4 (p. 236)

After 'satisfying (4)', add 'and $`\mu_{t,t}(x,\cdot)=\delta_x`$ for all $`t\in T`$ and $`x\in S`$'. This does not follow from (4): on $`S=\{0,1\}`$, the kernels $`\mu_{s,t}(x,\cdot)=\delta_0`$, $`s\le t`$, satisfy (4), but for the initial distribution $`\nu=\delta_1`$ relation (3) with $`s=t=0`$ would give $`X_0=0`$ a.s., whereas $`X_0=1`$ a.s.

**Checked in Lean:** [`Kallenberg.not_existsProcessOfChapmanKolmogorovWithoutIdentity`](../Kallenberg/Markov/ProcessLaws.lean), [`Kallenberg.const_dirac_counterexample`](../Kallenberg/Markov/ProcessLaws.lean).

### Corollary 12.18 (p. 268)

Require increments not to be a.s. zero only for the equivalence involving the strict-positive series. Retain the nonnegative-series equivalence and the displayed probability identities unchanged.

**Checked in Lean:** [`Kallenberg.tsum_and_not_tendsto_of_ae_eq_zero`](../Kallenberg/RandomWalk/WienerHopf.lean).

### Definition of stationarity preceding Theorem 12.19, proofs of Theorem 12.19 (i)–(ii) and Corollary 12.20, and Theorem 12.21 (i)–(ii) with its introduction (pp. 268, 269, 270, 271)

With the stated pushforward convention, the renewal shifts in 12.19–12.21 must be $`\theta_{-t}`$ restricted to the nonnegative half-line for $`t\ge0`$, so that a set $`B`$ receives the original mass of $`B+t`$.

**Checked in Lean:** [`Kallenberg.exists_stationary_delay_iff`](../Kallenberg/RandomWalk/StationaryRenewal.lean), [`Kallenberg.tendstoVaguelyInDistribution_occupationMeasure`](../Kallenberg/RandomWalk/RenewalTheorem.lean).

### Theorem 12.19 (iii), statement and proof (p. 269)

In Theorem 12.19 (iii) the Poisson characterization concerns the stationary version $`\eta`$. An ordinary renewal process with exponential spacings may still have its initial point fixed at zero.

**Checked in Lean:** [`Kallenberg.delay_eq_spacing_tfae_isPoissonProcess`](../Kallenberg/RandomWalk/StationaryRenewal.lean).

### Pure jump-type processes, introduction (p. 277)

The jump times of a pure jump-type process are said to be optional for the right-continuous filtration induced by the process, for an arbitrary measurable state space. This can fail when the $`\sigma`$-field does not separate the points: with the trivial $`\sigma`$-field on two points, the induced filtration is trivial, while the jump time may be random. Assume that $`S`$ is a Borel space, or more generally that the diagonal of $`S\times S`$ is measurable. For Theorem 13.9 it is enough that the processes used to define the rate kernel, one for each initial state, have optional jump times; this is not enough for Lemma 13.2 and Theorem 13.3.

**Checked in Lean:** [`Kallenberg.exists_hasTransitionKernels_isPureJumpPath_not_isStoppingTime_jumpTime`](../Kallenberg/Counterexamples/JumpOptionality.lean).

### Lemma 13.2 and Theorem 13.3 (pp. 278, 279)

In the discussion of pure jump processes preceding Theorem 13.1, and in Lemma 13.2 and Theorem 13.3, assume that the diagonal of $`S`$ is measurable, that is, belongs to $`\mathcal S \otimes \mathcal S`$. Otherwise the first jump time may be neither exponential nor independent of the shifted path.

**Checked in Lean:** [`Kallenberg.exists_isPureJumpPath_not_exponential_not_indepFun_not_isEmbeddedChain`](../Kallenberg/Counterexamples/HiddenCoordinate.lean).

### Construction preceding Proposition 13.7 (p. 282)

Before Proposition 13.7, assume that the state space has a measurable diagonal when constructing the rate kernel in (5). Measurability of individual singletons alone does not ensure measurability of $`x \mapsto \mu(x,\{x\})`$.

### Corollary 13.8 (p. 283)

In Corollary 13.8, assume that the measurable Abelian group $`S`$ is a standard Borel space. The compound Poisson representation is understood almost surely, on an extension of the probability space if needed.

**Checked in Lean:** [`Kallenberg.exists_hasStationaryIncrements_indep_not_isCompoundPoisson`](../Kallenberg/Counterexamples/CompoundPoisson.lean).

### Theorem 14.4, (ii) $`\Rightarrow`$ (i) (pp. 300, 301)

For $`d\ge2`$, condition (ii) does not imply (i); add to (ii) the requirement that $`\mathrm{Cov}(X_s,X_t)=a_s-a_0`$ for all $`s\le t`$. For a counterexample with $`d=2`$, let $`W,V`$ be independent Brownian motions, and put $`X^1=W`$ and $`X^2_t=V_t-(t\wedge1)(V_1+W_2-W_1)+((t-1)^+\wedge1)(W_1-V_2+V_1)`$. Then $`X=(X^1,X^2)`$ is a continuous Gaussian process, its components are Brownian motions, and $`\mathrm{Cov}(X^1_s,X^2_t)`$ is antisymmetric in $`s,t`$, so $`X_t-X_s`$ is $`N(0,(t-s)I)`$ for all $`s \lt t`$, as in (ii) with $`b=0`$ and $`a_t=tI`$. But $`X^2_2-X^2_1=W_1=X^1_1`$, so the increments are not independent; the implication (i) $`\Rightarrow`$ (ii), and the equivalence for $`d=1`$, are correct.

**Checked in Lean:** [`Kallenberg.not_hasIndepIncrementsIffIncrementLawsWithoutCrossCovariance`](../Kallenberg/Brownian/GaussianProcesses.lean), [`Kallenberg.exists_isGaussianProcess_not_hasIndepIncrements`](../Kallenberg/Brownian/GaussianProcesses.lean), [`Kallenberg.hasIndepIncrements_iff_covariance`](../Kallenberg/Brownian/GaussianProcesses.lean), [`Kallenberg.hasIndepIncrements_iff_isGaussianWithIncrementLaws`](../Kallenberg/Brownian/GaussianProcesses.lean).

### Prose preceding Proposition 14.7 (p. 302)

The representation preceding Proposition 14.7 should retain the independent initial value $`X_0`$ unless it is deterministic. A full-dimensional Brownian representation may require an extension of the probability space.

### Theorem 14.21 (pp. 312, 313)

In Theorem 14.21 retain the infinite-dimensional hypothesis on $`H`$ from the preceding paragraph. In dimension one, at order two, the condition on orthogonal elements is satisfied by both the zero map and the multiple integral.

**Correction.** For a separable, infinite-dimensional $`H`$ the multiple integral is the only continuous linear map with the stated values on tensor products of orthogonal elements (proved in Lean without separability being used: [`Kallenberg.existsUnique_multipleWienerItoIntegral`](../Kallenberg/WienerChaos/ChaosExpansion.lean)). In every dimension it is characterized by its values on all tensor products, given by Wick products.

**Checked in Lean:** [`Kallenberg.exists_extension_of_orthogonal_product_not_unique`](../Kallenberg/WienerChaos/ChaosExpansion.lean).

### Theorem 14.26 (ii) and Corollary 14.28 (pp. 316, 317, 318)

In Theorem 14.26 (ii) and Corollary 14.28 the series are orthogonal sums in $`L^2(P)`$, with almost sure equality of the resulting random variables. Uniqueness in Theorem 14.26 (ii) is among symmetric kernels $`f_n`$ such that the sum of $`n!\,\|f_n\|^2`$ is finite. With almost sure convergence of the partial sums alone it fails: there is a series of multiple integrals with constant term one whose partial sums tend to zero almost surely (this example has not been checked in Lean).

**Correction.** Every square-integrable functional of the process is, in a unique way, the sum in $`L^2(P)`$ of multiple integrals of symmetric kernels $`f_n`$ with sum of $`n!\,\|f_n\|^2`$ finite (proved in Lean: [`Kallenberg.existsUnique_symmetric_kernels_hasSum_multipleWienerItoIntegral`](../Kallenberg/WienerChaos/ChaosExpansion.lean)).

**Checked in Lean:** [`Kallenberg.existsUnique_symmetric_kernels_hasSum_multipleWienerItoIntegral`](../Kallenberg/WienerChaos/ChaosExpansion.lean), [`Kallenberg.hasSum_kernelIntegral_indicator_condExp`](../Kallenberg/MalliavinCalculus/ChaosConditioning.lean).

### Corollary 14.29 (p. 318)

Read “is $`B`$-adapted” as “has a $`B`$-adapted representative in $`L^2(\zeta,\lambda)`$”, that is, agrees $`(P\otimes\lambda)`$-a.e. with a $`B`$-adapted process. A given representative can differ from it on a $`\lambda`$-null set of times.

**Checked in Lean:** [`Kallenberg.exists_hasProcessChaosExpansion_not_aestronglyMeasurable`](../Kallenberg/MalliavinCalculus/AdaptedChaos.lean).

### Definition of a $`\nu`$-transform of a point measure (start of Chapter 15) (p. 323)

In the definition of a $`\nu`$-transform before Lemma 15.2, $`P_\mu`$ is a probability kernel from the admissible subset of $`\mathcal N_S`$ (where the transformed process is a.s. locally finite) to $`\mathcal N_T`$, rather than a kernel on a subset of $`\mathcal N_T`$.

### Lemma 15.2 (iv) (pp. 324, 325)

Delete the minus sign in front of $`\eta`$: the right side should be $`\exp\{\eta\log(1-p(1-e^{-f}))\}`$, as in the proof. For example, if $`\eta=\delta_s`$, $`p=\frac12`$ and $`f=\log2`$, both sides of the corrected formula equal $`\frac34`$, whereas the printed right side is $`\frac43`$.

**Checked in Lean:** [`Kallenberg.exists_isThinning_condExp_eq_and_exp_neg_integral_log_eq`](../Kallenberg/PointProcesses/LaplaceTransforms.lean).

### Theorem 15.5 (ii) and Exercises 15.3 and 15.5 (pp. 328, 343)

Theorem 15.5 (ii) requires almost sure local finiteness of the transformed intensity $`\xi\nu`$. By the conditional Borel–Cantelli lemmas, this condition is necessary and sufficient for the independently transformed points to form a locally finite point process. In Exercise 15.3 require $`\sum_k\mu_k`$ to be locally finite. In Exercise 15.5 require the pushed-forward directing measure $`\eta\circ f^{-1}`$ to be almost surely locally finite in the prescribed target localization. These exercise corrections have not been checked in Lean in their full stated generality.

**Checked in Lean:** [`Kallenberg.not_exists_isKernelTransform_count`](../Kallenberg/PointProcesses/CoxAndThinning.lean), [`Kallenberg.exists_extension_isKernelTransform_iff`](../Kallenberg/PointProcesses/CoxAndThinning.lean).

### Definition of an extended Poisson process immediately preceding Theorem 15.10 and proof of Theorem 15.10 (p. 332)

In Theorem 15.10 project bounded marked restrictions before applying the unmarked argument, and use $`\widehat{\mathcal T}`$ for the unmarked test sets. The fixed-atom family must be independent of the diffuse restriction.

**Checked in Lean:** [`Kallenberg.exists_isExtendedPoissonProcessWithoutIndepOfComplement_not_identDistrib`](../Kallenberg/PointProcesses/MarkedPoisson.lean), [`Kallenberg.not_forall_hasIndepMarkedMasses_of_isExtendedPoissonProcessWithoutIndepOfComplement`](../Kallenberg/Counterexamples/ExtendedPoisson.lean).

### Corollary 15.13 (iii) (p. 334)

In Corollary 15.13 assume that the mark space is nonempty. Otherwise the zero process on a singleton times the empty space satisfies (i) and (ii), although the probability kernel required by (iii) cannot exist.

**Checked in Lean:** [`Kallenberg.multivariatePoissonCriteria_tfae`](../Kallenberg/PointProcesses/PoissonCriteria.lean).

### Theorem 15.14 (pp. 334, 335)

Theorem 15.14 (i) requires a nonzero diffuse base measure or an exception for the zero measure on a singleton. On that space the deterministic unit point mass is invariant under every self-map but violates the asserted marginal characterization.

**Checked in Lean:** [`Kallenberg.isSymmetricUnder_zero_not_mixed`](../Kallenberg/PointProcesses/PoissonCriteria.lean).

### Prose after Theorem 15.15 (p. 336)

For the compensator image to be unit-rate Poisson on the entire half-line, require an almost surely unbounded compensator or complete the time-changed process with an independent Poisson tail.

**Checked in Lean:** [`Kallenberg.isPoissonProcess_map_clock`](../Kallenberg/LevyProcesses/RandomTimeChange.lean), [`Kallenberg.exists_isPoissonProcess_restrict_eq_map_clock`](../Kallenberg/LevyProcesses/RandomTimeChange.lean), [`Kallenberg.exists_not_isPoissonProcess_map_clock`](../Kallenberg/LevyProcesses/RandomTimeChange.lean).

### Corollary 15.16 (pp. 336, 337)

Define the Poisson reductions as images under the forward cumulative compensator maps. Use inverse clocks only to express the resulting counting processes by time reparameterization.

**Checked in Lean:** [`Kallenberg.exists_not_isPoissonProcess_map_inverseClock`](../Kallenberg/LevyProcesses/RandomTimeChange.lean).

### Corollary 15.16 (pp. 336, 337)

In Corollary 15.16, take the compensators and quasi-left-continuity of all the $`\xi_k`$ relative to one common filtration.

**Checked in Lean:** [`Kallenberg.isPoissonProcess_and_iIndepFun_map_clock`](../Kallenberg/LevyProcesses/RandomTimeChange.lean).

### Theorem 15.17 (p. 337)

Restrict the equivalence to the induced filtration, with the joint independence required in the correction to Theorem 15.10, or add to condition (ii) the independence of each future restriction from the present filtration. In the proof, the void martingale requires the positive exponential of the compensator.

**Checked in Lean:** [`Kallenberg.exists_isExtendedPoissonProcess_not_exists_compensator_ae_eq`](../Kallenberg/LevyProcesses/RandomTimeChange.lean).

### Theorem 16.2, last sentence (p. 346)

Replace $`a=\sigma'\sigma`$ by $`a=\sigma\sigma'`$ in the uniqueness assertion.

**Checked in Lean:** [`Kallenberg.exists_isLevyItoRepresentation_transpose_mul_self_ne`](../Kallenberg/LevyProcesses/LevyItoRepresentation.lean).

### Theorem 16.3 (i), equation (3) and footnote 4, and proof of Theorem 16.3 (pp. 347, 348, 349, 352)

Interpret (3) off the fixed sites using $`E\eta`$. At the fixed sites impose Proposition 16.5 (ii), with $`\xi_s=\Delta X_s`$, and specify $`\Delta b_s=E[\xi_s1_{\{\lvert\xi_s\rvert\le1\}}]`$. In the proof separate the whole fixed jumps before applying the independence argument, use these two integrability conditions, and replace the final reference to Proposition 19.2 by Proposition 16.9.

**Checked in Lean:** [`Kallenberg.exists_isAdditiveDecomposition`](../Kallenberg/LevyProcesses/IndependentIncrements.lean), [`Kallenberg.hasIndepIncrements_of_isAdditiveDecomposition`](../Kallenberg/LevyProcesses/IndependentIncrements.lean).

### Lemma 16.8 (pp. 350, 351)

Require almost surely $`\lvert\Delta X_t\rvert\lvert\Delta Y_t\rvert=0`$ simultaneously for all $`t \gt 0`$, as in the other suggestion on this lemma. In addition, for each fixed $`t \gt 0`$, require that either $`\Delta X_t=0`$ almost surely or $`\Delta Y_t=0`$ almost surely. The choice may depend on $`t`$, but not on the outcome. Continuity in probability of one process suffices for this additional condition. The proof must also account for simultaneous jumps introduced by normalizing the characteristic functions.

**Checked in Lean:** [`Kallenberg.exists_pathJump_eq_zero_or_and_not_indepFun`](../Kallenberg/LevyProcesses/IndependentIncrements.lean), [`Kallenberg.indepFun_iff_of_pathJump_eq_zero_or`](../Kallenberg/LevyProcesses/IndependentIncrements.lean).

### Lemma 16.8, statement (p. 350)

In Lemma 16.8 require $`\lvert\Delta X\rvert\lvert\Delta Y\rvert=0`$ simultaneously at all times almost surely, together with exclusion of common fixed jump sites. Orthogonal vector jumps can encode the same Poisson process.

**Checked in Lean:** [`Kallenberg.indepFun_iff_of_pathJump_eq_zero_or`](../Kallenberg/LevyProcesses/IndependentIncrements.lean).

### Definition of $`\mathcal F`$-Lévy processes and remark on the strong Markov property (printed p. 353) (p. 353)

Define an $`\mathcal F`$-Lévy process for the strong Markov assertion as an adapted, almost surely rcll Lévy process with $`X_0=0`$ a.s. and with future increments independent of the corresponding past filtration. Adaptedness and increment independence alone permit the deterministic process $`X_t=t^2`$.

**Checked in Lean:** [`Kallenberg.identDistrib_and_indep_of_isLevyProcess_of_isStoppingTime`](../Kallenberg/LevyProcesses/SemimartingaleIncrements.lean).

### Corollary 16.17 (p. 357)

In Corollary 16.17, the condition that the random walks start at 0 is omitted. The definition in Chapter 12 leaves the start free, and the hypothesis controls only the value at the index $`k_n`$. For $`X = 0`$, $`k_n = n`$ and the deterministic walks with $`j`$-th value $`1 - j/n`$, the value at $`k_n`$ is 0, but every copy of the time-changed walk starts at 1, so that it does not converge to $`X`$ uniformly in probability on bounded intervals.

**Checked in Lean:** [`Kallenberg.exists_isRandomWalkFrom_not_tendstoInMeasure_runningSup_comp_poissonCounting`](../Kallenberg/LevyProcesses/PoissonizedWalks.lean).

### Proposition 16.19 (pp. 358, 359)

Require $`X`$ to be Lévy for the filtration relative to which $`V`$ is predictable, or expressly use its induced completed filtration. In the proof, delete zero marks or restrict the transformed point process to nonzero marks before applying Theorem 15.15.

**Checked in Lean:** [`Kallenberg.exists_not_identDistrib_finiteVariationIntegral_inverseClock`](../Kallenberg/LevyProcesses/CouplingAndTimeChange.lean).

### Local characteristics, before Theorem 16.20 (p. 359)

Before Theorem 16.20, the drift component of the local characteristics cannot be taken continuous for a general semimartingale: it is predictable, right-continuous with left limits, of locally finite variation, and may jump. For the deterministic unit step $`1_{[1,\infty)}(t)`$, with jump of size 1, the compensator of the jump measure is the jump measure itself, the compensated small jumps vanish, and the drift is the step.

**Checked in Lean:** [`Kallenberg.isLocalCharacteristics_unitStep_and_not_exists_continuous`](../Kallenberg/Semimartingales/LocalCharacteristics.lean).

### Theorem 16.22, Lemma 16.23 (ii) and Corollary 16.24 (pp. 361, 362, 363, 364)

In 16.22, 16.23 (ii) and 16.24, the initial values must be controlled, for example by assuming that both processes start at 0. The constant processes $`X=1`$ and $`Y=0`$ have the same characteristics, all zero, and are non-decreasing and locally symmetric, but their maximal moments and tails are not comparable. In the proof of 16.22, the shifted processes must be restarted increments, that is, the value at the time of the shift is subtracted. Part (i) of 16.23 is not affected.

**Checked in Lean:** [`Kallenberg.isTangential_const_one_zero`](../Kallenberg/Semimartingales/TangentialMaxima.lean).

### Scalar Laplace transform preceding the resolvent (p. 370)

The scalar Laplace identity for $`e^{at}`$ requires $`\lambda \gt a`$. Positivity of $`\lambda`$ alone suffices when $`a\le0`$.

### Theorem 17.24, statement preceding (17), proof of (ii) $`\Rightarrow`$ (i), and proof of (17) (pp. 385, 386)

In Theorem 17.24 the spatial variable in (17) belongs to $`\mathbb R^d`$. Interpret exit evaluations on finite exits and polynomial tests through compactly supported local representatives.

### Theorem 17.25 (iv) (pp. 386, 387, 388)

In Theorem 17.25 (iv), require convergence of the paths whenever the initial laws converge in the one-point compactification $`\hat S`$, where the limiting law may charge infinity. With convergence of the initial laws in $`S`$ only, (iv) does not imply (i)–(iii) when $`S`$ is not compact: on $`S = \mathbb{N}`$, let the $`n`$-th process jump from $`n`$ to $`0`$ at rate 1 and be constant otherwise. Its paths converge to the constant process for all initial laws converging in $`S`$, but for $`n \ge 1`$ the semigroup error on $`1_{\{0\}}`$ is $`1 - e^{-t}`$ in the uniform norm.

**Checked in Lean:** [`Kallenberg.exists_fellerPathsTendstoFrom_range_and_not_tendsto`](../Kallenberg/FunctionalConvergence/FellerProcessLimits.lean).

### Theorem 17.28 (pp. 388, 389)

In Theorem 17.28 (iv), allow the limiting initial law to charge infinity, as in the correction to Theorem 17.25; otherwise (iv) does not imply the other conditions (chains on $`\mathbb{N}`$ that step from $`n`$ to $`0`$ with small probability). For the argument through Feller processes, and for the formulation with approximants in $`C_0(S)`$, assume also $`U_n C_0(S) \subseteq C_0(S)`$. This assumption is not needed for every formulation: for arbitrary probability kernels, the equivalence of (i)–(iii) holds with bounded measurable approximants and uniform convergence.

**Checked in Lean:** [`Kallenberg.exists_markovChainPathsTendstoFrom_range_and_not_tendsto`](../Kallenberg/FunctionalConvergence/MarkovChainLimits.lean), [`Kallenberg.exists_tendsto_markovChain_and_not_approximated`](../Kallenberg/FunctionalConvergence/MarkovChainLimits.lean).

### Equation (12) in the discussion preceding Corollary 18.19 (p. 409)

In equation (12), take $`\tau_n=n\wedge\inf\{t\ge0:\rho(X_t,D^c)\le1/n\}`$. Restricting the search interval without capping an empty hitting time can destroy monotonicity and announcement.

**Checked in Lean:** [`Kallenberg.isAnnouncedBy_firstExitTime`](../Kallenberg/StochasticCalculus/Ito.lean).

### Theorem 19.5 (ii), final assertion and its proof, and proof of Theorem 19.5 (i), first display (pp. 421, 422)

Restrict the unbounded-clock assertion in Theorem 19.5 to single-valued analytic functions or impose an additional condition excluding convergent lifts. In the first Itô expansion evaluate each first derivative at $`M`$.

**Checked in Lean:** [`Kallenberg.strictMono_and_tendsto_integral_sq_norm_deriv_brownian`](../Kallenberg/BrownianCalculus/PlanarMaps.lean).

### Definition before Theorem 19.9, Theorem 19.9 (ii), and Lemma 19.10 (i) and its proof (pp. 424, 425)

Require $`B_0=0`$ a.s. in the definition of an $`\mathcal F`$-Brownian bridge, or require $`X_0=0`$ a.s. in both numbered statements. For general $`\mathcal F_0`$-measurable $`X_0`$, subtract $`X_0\lambda V`$ from the right-hand sides of (4) and Lemma 19.10 (i).

### Theorem 19.9 (ii) and Lemma 19.10 (i) (pp. 424, 425)

Replace the endpoint integrals $`(V^t\cdot X)_1`$ and $`\int_0^1 V\,dX`$ by the limits in probability of $`(V^t\cdot X)_u`$ and $`\int_0^u V\,dX`$ as $`u\uparrow 1`$. Alternatively, assume that $`V^t\in L(X)`$ in Theorem 19.9 (ii) and $`V\in L(X)`$ in Lemma 19.10 (i).

**Checked in Lean:** [`Kallenberg.exists_not_isExtendedSemimartingaleIntegrand_of_isFiltrationBrownianBridge`](../Kallenberg/BrownianCalculus/Invariance.lean).

### Proposition 19.17 (pp. 431, 432)

In Proposition 19.17, let $`V`$ be a progressive version of the sum of the series in $`L^2(P\times dt)`$. For almost every $`t`$ the series also converges in $`L^2(P)`$ to $`V_t`$; no convergence is asserted at every $`t`$.

**Checked in Lean:** [`Kallenberg.exists_isStronglyProgressive_isTerminalIntegral_of_hasSum_kernelIntegral`](../Kallenberg/MalliavinCalculus/IteratedIntegrals.lean).

### Lemma 19.18 (v) (pp. 432, 433)

In (v), only one implication holds under the printed assumptions: if $`XZ`$ is a local $`P`$-martingale, then $`X`$ is a local $`Q`$-martingale. The converse is false in general. The equivalence holds if, in addition, $`P\ll Q`$ on $`\mathcal F_t`$ for every $`t\ge0`$.

**Checked in Lean:** [`Kallenberg.exists_isLocalMartingale_not_isLocalMartingale_mul`](../Kallenberg/BrownianCalculus/ChangeOfMeasure.lean).

### Lemma 19.19 and Theorem 19.23 (pp. 433, 435, 436)

State the equivalence and exponential density on raw induced canonical $`\sigma`$-fields, or on compatible finite-horizon completions rather than the globally completed filtration. Lemma 19.19 requires no corresponding correction.

**Checked in Lean:** [`Kallenberg.exists_isCameronMartinDensity_not_absolutelyContinuous_map_translate`](../Kallenberg/BrownianCalculus/CameronMartin.lean).

### Theorem 19.20, drift correction, and proof of Proposition 19.21 (ii) (pp. 433, 434)

Interpret $`Z^{-1}\cdot[M,Z]`$ under $`Q`$ through the intervals stopped at $`\tau_n=\inf\{t\ge0:Z_t \lt 1/n\}`$. In Proposition 19.21 (ii), establish equality of the two stochastic integrals by common elementary approximation, local absolute continuity and the covariation Cauchy inequality.

### Theorem 19.23 (iii) and proof of (i) $`\Rightarrow`$ (ii)–(iii) (pp. 435, 436)

In Theorem 19.23, establish locally finite variation of the deterministic semimartingale $`h`$ before invoking uniqueness of decomposition. The density identity in (iii) holds on each raw induced canonical $`\sigma`$-field $`\mathcal F_t`$, $`t \lt \infty`$. Under the stated local $`L^2`$ assumption it need not hold on $`\mathcal F_\infty`$, and global completion can invalidate it even at time zero.

### Theorem 20.17 (ii) and proofs of Theorem 20.17 (i)–(ii) (pp. 455, 457, 458)

In Theorem 20.17 (i), choose $`u \gt 0`$ with $`uc \lt 1`$. Interpret the formulas at $`c=0`$ by continuity.

### Lemma 20.18 (p. 456)

Assume that $`N`$ is adapted and $`N_0`$ is integrable. Retain $`N_0`$ in the optional-sampling calculation instead of writing $`EN_\tau`$ solely as the sum of jumps.

**Checked in Lean:** [`Kallenberg.exists_condExp_pathJump_eq_zero_not_martingale`](../Kallenberg/Semimartingales/JumpDecomposition.lean).

### Lemma 20.19 (pp. 456, 457)

Restrict the $`X`$ assertion to $`0\le c \lt 1`$ and define both coefficients at zero by continuity. Keep $`Y`$ for finite $`c`$ with localization, and correct the stochastic-logarithm reconstruction to $`X-1`$.

**Checked in Lean:** [`Kallenberg.exists_not_supermartingale_exp_indicator`](../Kallenberg/Semimartingales/ExponentialInequalities.lean).

### Theorem 21.1 (p. 466)

Properties (i) and (ii) do not determine the closed operator $`D_p`$. On $`H=\mathbb R`$, differentiation on each of the two open half-lines also has them, and gives the indicator of the positive half-line the derivative zero. Define $`D_p`$ as the closure of the operator given by (2) on the class $`S`$; it is the smallest closed linear operator with properties (i) and (ii).

**Correction.** The closure of the derivative on smooth cylindrical variables is a closed linear operator with properties (i) and (ii). It is contained in every other such operator, and it is the only one for which the smooth cylindrical variables form a core.

**Checked in Lean:** [`Kallenberg.exists_satisfiesMalliavinAxioms_not_le_hasMalliavinDerivative`](../Kallenberg/MalliavinCalculus/MalliavinOperators.lean).

### Theorem 21.7 (i), proof of Corollary 21.8 (i), and proofs of Corollaries 21.11 and 21.13 (pp. 470, 471, 472)

Read the derivative formula in Theorem 21.7 (i) as a product-almost-everywhere identity. In Corollary 21.8 prove necessity by identifying the derivative’s Hermite coefficients through Gaussian integration by parts and applying Parseval. Justify the sectionwise calculations in Corollary 21.11 in the product space and choose a jointly measurable version satisfying both assertions of Corollary 21.13.

### Theorem 21.7 (i) and Theorem 21.20 (pp. 470, 475, 476)

In Theorems 21.7 (i) and 21.20, the derivative formulas are identities in $`L^2(P \otimes \mu)`$, hence hold almost surely for $`\mu`$-almost every $`t`$. For validity at each fixed $`t`$, suitable representatives must first be chosen.

**Checked in Lean:** [`Kallenberg.exists_isSymmetricKernel_not_forall_ae_eq_kernelIntegral`](../Kallenberg/MalliavinCalculus/IntegralDerivativesAtTimes.lean), [`Kallenberg.exists_memMalliavinSobolevProcess_not_forall_ae_eq_add_divergence`](../Kallenberg/MalliavinCalculus/CommutationAtTimes.lean).

### Definition immediately before Corollary 21.16 and opening of its partial proof (p. 474)

In the definition before Corollary 21.16 require $`DX`$ in $`L^2(P\otimes\mu^2)`$. In the proof take $`X`$ in $`L^2(P\otimes\mu)`$.

### Statement of Corollary 21.16 and end of its proof following Corollary 21.19 (pp. 474, 475)

In Corollary 21.16, inclusion holds in general and is strict precisely when $`\dim L^2(\mu)\ge 2`$. In the strict-inclusion proof of Corollary 21.16, choose disjoint measurable sets $`A`$ and $`B`$ of finite, strictly positive measure so that both indicators belong to $`L^2(\mu)`$.

**Correction.** The inclusion holds in general. It is strict when there are two disjoint measurable sets of positive finite measure (both proved in Lean). In dimension 0 the two domains coincide (proved in Lean), and in dimension 1 they also coincide, because every kernel is then symmetric (proved in Lean).

**Checked in Lean:** [`Kallenberg.exists_isIsonormal_not_exists_hasDivergence_not_memMalliavinSobolevProcess`](../Kallenberg/MalliavinCalculus/DivergenceDomain.lean), [`Kallenberg.hasDivergence_of_memMalliavinSobolevProcess`](../Kallenberg/MalliavinCalculus/DivergenceDomain.lean), [`Kallenberg.exists_hasDivergence_not_memMalliavinSobolevProcess_of_disjoint`](../Kallenberg/MalliavinCalculus/DivergenceDomain.lean), [`Kallenberg.not_exists_divergence_not_memMalliavinSobolevProcess_of_measure_eq_zero`](../Kallenberg/MalliavinCalculus/DivergenceDomain.lean), [`Kallenberg.exists_memMalliavinSobolevProcess_of_hasDivergence_of_forall_disjoint`](../Kallenberg/MalliavinCalculus/DivergenceDomainEquality.lean).

### Introduction preceding Theorem 21.23 and proofs of Theorems 21.23 and 21.24 (pp. 478, 479, 480)

Interpret the infinite-dimensional OU process cylindrically. In Theorem 21.23 insert $`h`$ in the Gaussian innovation term, and in Theorem 21.24 use the squared norm of $`J_n\xi`$.

### Theorem 21.26 and Corollary 21.27 (p. 481)

In Theorem 21.26, assume in addition that $`f`$ is of class $`C^2`$ and that the second partial derivatives of $`f`$, evaluated at $`\zeta\bar h`$, are square integrable. For smooth variables as defined in the chapter, $`\xi`$ need not belong to the domain of $`L`$: take $`f(x)=\int_0^x \sin(\exp(y^2))\,dy`$ and $`\xi=f(\zeta h)`$ with $`\|h\|=1`$. In the first display of the proof, the sum is over $`i\le n`$. Under these assumptions $`D\xi`$ need not belong to $`\mathcal S_H`$, but it still belongs to $`\mathcal D^*`$, with the displayed value of $`D^*(D\xi)`$, by approximation.

**Correction.** The formula under these assumptions and the counterexample, where $`f`$ is even infinitely differentiable with $`|f'|\le1`$, are proved in Lean. Corollary 21.27 holds as printed (proved in Lean).

**Checked in Lean:** [`Kallenberg.exists_isSmoothCylinder_not_exists_hasOrnsteinUhlenbeckGenerator`](../Kallenberg/MalliavinCalculus/GeneratorCalculus.lean), [`Kallenberg.isSmoothCylinder_and_not_exists_hasOrnsteinUhlenbeckGenerator`](../Kallenberg/MalliavinCalculus/GeneratorCalculus.lean), [`Kallenberg.hasOrnsteinUhlenbeckGenerator_cylinder`](../Kallenberg/MalliavinCalculus/GeneratorCalculus.lean), [`Kallenberg.hasOrnsteinUhlenbeckGenerator_chain_rule`](../Kallenberg/MalliavinCalculus/GeneratorCalculus.lean).

### Theorem 21.31 (p. 484)

Assume that $`D\xi/\|D\xi\|^2`$, and not only $`D\xi`$, belongs to the domain of $`D^*`$. Without this, the cube of a standard normal variable satisfies the printed assumptions, but its law has no bounded continuous density.

**Correction.** If $`D\xi/\|D\xi\|^2`$ belongs to the domain of $`D^*`$, the law of $`\xi`$ has the displayed density, and it is continuous, nonnegative and bounded (proved in Lean: [`Kallenberg.continuous_bounded_density_of_hasDivergence_normalized_gradient`](../Kallenberg/MalliavinCalculus/MalliavinOperators.lean)).

**Checked in Lean:** [`Kallenberg.exists_hasDivergence_gradient_not_exists_bounded_continuous_density`](../Kallenberg/MalliavinCalculus/MalliavinOperators.lean).

### Lemma 22.5 (p. 492)

Require all Brownian paths to be continuous, or assert optionality for the completed filtration. The law and moment formulas need no change.

**Checked in Lean:** [`Kallenberg.exists_isBrownianReal_not_isStoppingTime_pairHittingTime`](../Kallenberg/FunctionalConvergence/SkorohodEmbedding.lean).

### Definition of $`f_3`$ immediately before Lemma 22.12 and the lemma's measurability assertion (pp. 495, 496)

The last-opposite-sign functional as defined need not be Borel measurable on càdlàg path space. Allow either the value or its left limit to have nonpositive product with the terminal value, taking the result to be one when the terminal value vanishes.

**Checked in Lean:** [`Kallenberg.measurable_positiveTime_and_firstMaximumTime_and_lastOppositeTime`](../Kallenberg/FunctionalConvergence/PathFunctionals.lean).

### Corollary 22.14 (ii) (p. 497)

In Corollary 22.14 (ii), require positive variance. Treat zero variance separately using the normalization without division by $`\sigma`$, whose limit is zero.

**Checked in Lean:** [`Kallenberg.not_tendstoInDistribution_renewalCountingProcess_of_dirac`](../Kallenberg/FunctionalConvergence/RenewalLimitTheorems.lean).

### Theorem 22.20 (p. 502)

Add the assumption that every random walk starts at zero.

**Checked in Lean:** [`Kallenberg.exists_isRandomWalkFrom_not_tendstoInMeasure_runningSup`](../Kallenberg/FunctionalConvergence/VectorWalkApproximation.lean).

### Theorem 23.7 (p. 511)

Replace initial tightness by tight marginals on a dense time set, or assume that the state space is proper. Retain the Hölder conclusion.

**Checked in Lean:** [`Kallenberg.exists_edist_rpow_le_not_isTightMeasureSet`](../Kallenberg/FunctionalConvergence/ContinuousLimitTheorems.lean).

### Definition of locally uniform convergence in distribution preceding Theorem 23.9 and Theorem 23.9 (ii)–(iii) (pp. 512, 513, 514)

For locally uniform convergence of arbitrary càdlàg processes, specify an evaluation-measurable coupling interpretation or assume measurability into the locally uniform Borel space. Coordinate measurability alone does not ensure the latter.

### Theorem 23.11 and Lemma 23.12 (pp. 514, 515)

In Theorem 23.11, and in Lemma 23.12, which refers to its condition, “bounded $`X^n`$-optional times $`\tau_n`$” should mean times bounded by one constant that does not depend on $`n`$. If each $`\tau_n`$ only has its own bound, the equivalence in Lemma 23.12 fails: take $`X^n = 1_{[n + 1/(n+1), \infty)}`$ and $`\tau_n = n`$, with $`h_n = 1/(n+1)`$. Theorem 23.11 is true under either reading if, for $`s\le t`$, the distance $`\rho(X^n_s,X^n_t)`$ is measurable for the filtration induced by $`X^n`$ at time $`t`$, which always holds when $`S`$ is separable.

**Checked in Lean:** [`Kallenberg.exists_isEquicontinuousAtTimes_and_edist_eq_one`](../Kallenberg/FunctionalConvergence/OptionalTimeCriteria.lean).

### Theorem 23.14 (p. 516)

In Theorem 23.14, the condition that all the random walks start at zero is omitted. It is needed: take $`m_n = n`$, $`Y^n_k = 1 - k/n`$ and $`X \equiv 0`$ in dimension one. Then $`X^n_1 = 0`$ but $`X^n_0 = 1`$, so $`X^n`$ does not converge to $`X`$ in either path topology.

**Checked in Lean:** [`Kallenberg.exists_isRandomWalkFrom_tendstoInDistribution_eval_one_not_tendstoInDistribution`](../Kallenberg/FunctionalConvergence/WalkInitialOffset.lean).

### Lemma 23.17 (p. 518)

Require the measurable nonnegative test function to be bounded as well as boundedly supported.

**Checked in Lean:** [`Kallenberg.exists_tendstoInLawVague_not_tendstoInDistribution_lintegral`](../Kallenberg/VagueConvergence/RandomMeasureConvergence.lean).

### Theorem 23.25 (pp. 525, 526)

Require the semiring to be dissecting as well as the ambient ring, and work in its generated ring where needed. The necessity direction is unchanged.

**Checked in Lean:** [`Kallenberg.exists_isSetSemiring_tendsto_measure_eq_zero_not_tendstoInLawVague`](../Kallenberg/VagueConvergence/PointProcessConvergence.lean).

### Theorem 24.14 (pp. 546, 547)

Define the finite-rate domain by local absolute continuity, zero initial value, and square integrability of the drift-subtracted derivative. Equivalently, replace $`H_\infty`$ by its image under the solution map.

**Checked in Lean:** [`Kallenberg.not_hasLargeDeviationPrinciple_with_deriv_mem_l2`](../Kallenberg/LargeDeviations/PerturbedSystems.lean).

### Corollary 25.8 (ii) (pp. 562, 563)

Corollary 25.8 (ii) requires control of the early columns, for example a uniform bound over $`m`$ on the $`L^p`$ norms in each fixed column. For $`p \gt 1`$, joint $`L^p`$ convergence is insufficient, even with the integrable envelope of part (i). For $`p=1`$, that envelope gives the required bound.

**Checked in Lean:** [`Kallenberg.exists_tendsto_eLpNorm_not_tendsto_eLpNorm_average`](../Kallenberg/ErgodicTheory/DominatedErgodicCounterexample.lean), [`Kallenberg.tendsto_eLpNorm_inv_mul_sum_varying_sub_condExp_invariants`](../Kallenberg/ErgodicTheory/PointwiseErgodicTheorem.lean).

### Corollary 25.18 (p. 569)

Use the almost-sure invariant $`\sigma`$-field of the process, or explicitly assume a jointly measurable shift realization when using exact invariance.

**Checked in Lean:** [`Kallenberg.exists_isStationaryProcess_not_tendsto_condExp_jointInvariants`](../Kallenberg/ErgodicTheory/ConvexAverages.lean).

### Theorem 25.25 and related continuous-time exercises (pp. 576, 578, 584)

Formulate both triples on a specified shift-stable measurable path space whose shift action is jointly measurable in time and path. Continuous and cadlag path spaces provide standard specializations.

**Checked in Lean:** [`Kallenberg.exists_identDistrib_shiftPath_not_tendsto_etvDist`](../Kallenberg/ErgodicTheory/ShiftCoupling.lean), [`Kallenberg.exists_eq_on_jointInvariants_shiftPath_not_identDistrib`](../Kallenberg/ErgodicTheory/ShiftCoupling.lean).

### Theorem 26.10, statement and second proof (pp. 595, 596, 597)

In continuous time, assume measurability of the transition probabilities jointly in time and state; leave the discrete-time result unchanged. In the alternative proof, replace the unprimed residual condition by $`\nu'B=0`$ and normalize the residual mixture when nonzero, treating zero mass separately.

**Checked in Lean:** [`Kallenberg.exists_forall_isSpaceTimeInvariant_const_and_not_isStronglyErgodic`](../Kallenberg/ErgodicTheory/SpaceTimeInvariance.lean).

### Theorem 26.11 (pp. 597, 598)

For continuous time, require a specified path realization with jointly measurable shifts, such as continuous or cadlag paths; the discrete-time equivalence remains unchanged.

**Checked in Lean:** [`Kallenberg.exists_jointInvariants_trivial_and_not_isWeaklyErgodic`](../Kallenberg/ErgodicTheory/WeakErgodicity.lean).

### Lemma 27.1 (pp. 612, 613, 614)

In real time, use measurable path events invariant almost surely under each shift to define the process invariant field, with the corresponding repair to Corollary 25.18. For each $`n`$, require the sample to have the distribution of $`(X_{t_i}(\omega))_{i\ge1}`$ under $`P\otimes\mu_n`$. This holds, for example, if the sampling sequence is independent of a $`\sigma`$-field $`\mathcal G`$ for which $`X`$ is jointly $`\mathcal B(\mathbb R)\otimes\mathcal G`$-measurable. Independence of the sampling sequence from $`\sigma(X_t:t\in\mathbb R)`$ alone is insufficient. A stationary measurable process can vanish almost surely at each fixed time while every sampled value is almost surely one, even for asymptotically invariant sampling laws with independent coordinates. In integer time, exact invariance and independence of the sampling sequence from the process-generated $`\sigma`$-field suffice.

**Checked in Lean:** [`Kallenberg.exists_isStationaryProcess_not_tendstoInLaw_sampleLaw`](../Kallenberg/ErgodicTheory/InvariantSampling.lean), [`Kallenberg.exists_indepFun_process_forall_ae_eq_zero_and_forall_ae_sample_eq_one`](../Kallenberg/ErgodicTheory/SamplingLaws.lean), [`Kallenberg.hasLaw_sample_of_indep`](../Kallenberg/ErgodicTheory/SamplingLaws.lean), [`Kallenberg.tendstoInDistribution_sample_real`](../Kallenberg/ErgodicTheory/InvariantSampling.lean), [`Kallenberg.tendstoInDistribution_sample_int`](../Kallenberg/ErgodicTheory/InvariantSampling.lean).

### Remark after Theorem 27.10 (uniqueness of the representation) (p. 621)

In the remark on uniqueness after Theorem 27.10, $`\sigma`$ and $`(\beta_j)`$ are not a.s. unique or $`X`$-measurable without further conventions, since replacing $`(\sigma, B)`$ by $`(-\sigma, -B)`$ (even with an independent random sign) or inserting zero terms into $`(\beta_j)`$ leaves $`X`$ unchanged. What $`X`$ uniquely determines a.s. (and measurably) is $`\alpha`$, $`|\sigma|`$, and the multiset of nonzero jump coefficients $`\beta_j`$, hence the directing pair $`(\alpha, \nu)`$.

### Proposition 27.15 (pp. 625, 626)

Require the matrix to be independent of the entire Gaussian or Brownian driver. In (ii), the representation holds almost surely at each fixed time. For simultaneous equality almost surely, one may take a continuous modification of $`X`$, which need not be indistinguishable from the original process. If $`X`$ already has almost surely right-continuous paths, simultaneous equality follows directly.

**Checked in Lean:** [`Kallenberg.exists_not_isRotatable_toEuclideanLin_isStandardGaussianSequence`](../Kallenberg/Exchangeability/RotatableProcesses.lean), [`Kallenberg.exists_not_hasRotatableIncrements_toEuclideanLin_isBrownianVec`](../Kallenberg/Exchangeability/RotatableProcesses.lean), [`Kallenberg.exists_not_hasRotatableIncrements_toEuclideanLin_isBrownianVecOnUnitInterval`](../Kallenberg/Exchangeability/RotatableProcesses.lean).

### Corollary 28.2, displays (3) and (4), and Theorem 28.3 (iii) and (iv) (pp. 633, 634)

In display (3), tag coding indices by their coordinate face, equivalently use zero-padded vectors. This makes the separate variables explicit in display (4) the general convention. In Theorem 28.3, the equalities in (iii) and (iv) hold almost surely, for all $`i\ne j`$, as in (i).

**Checked in Lean:** [`Kallenberg.exists_not_isSeparatelyExchangeable_of_isUniformFamily`](../Kallenberg/Exchangeability/ArrayRepresentation.lean), [`Kallenberg.identDistrib_offDiag_exists_isFiberwiseMeasurePreserving_tfae`](../Kallenberg/Exchangeability/ContractableArrays.lean).

### Lemma 28.8 (p. 638)

In Lemma 28.8, assume that the index set $`I`$ is nonempty and that the variables $`\xi_j`$ take values in a standard Borel space. The value space of the $`\eta_j`$ may be arbitrary.

**Checked in Lean:** [`Kallenberg.exists_condIndepField_not_exists_measurable_coding`](../Kallenberg/Exchangeability/CodingCounterexamples.lean).

### Statements of Proposition 28.9 and Lemma 28.10, and opening of the proof of Proposition 28.9 (i) (pp. 639, 640)

In Proposition 28.9 and Lemma 28.10 impose the fixed-point exclusion only on nonidentity group elements, retaining distributional invariance for the entire group.

**Checked in Lean:** [`Kallenberg.exists_invariant_coding`](../Kallenberg/Exchangeability/ConditionalCoding.lean), [`Kallenberg.exists_measurable_smul_mul_eq`](../Kallenberg/Exchangeability/InvariantCoding.lean).

### Proposition 28.12 (p. 642)

In Proposition 28.12, assume that the entries of $`\xi`$ take values in a standard Borel space. No such restriction is needed on the value space of $`\eta`$.

**Checked in Lean:** [`Kallenberg.exists_isContractableOnSets_not_exists_measurable_inverse_coding`](../Kallenberg/Exchangeability/CodingCounterexamples.lean).

### Lemma 28.16, definition of $`\eta^n`$, (36), and final sentence of the proof (p. 648)

In Lemma 28.16, condition in (36) on all inputs indexed by subsets of $`\{n,n+1,\ldots\}`$, including those containing $`n`$, and retain the coding variables indexed by the sets containing $`n`$ in the final step of the proof. The smaller conditioning array fails already for $`d=2`$, for independent $`U(0,1)`$ variables assigned to the nonempty sets according to their largest index.

**Checked in Lean:** [`Kallenberg.exists_extension_condIndepField_isLeast_of_forall_hasUniformCodingOnSets`](../Kallenberg/Exchangeability/ArrayInversion.lean), [`Kallenberg.not_exists_condIndepField_forall_lt_max`](../Kallenberg/Exchangeability/ArrayInversion.lean).

### Definition of marked partitions before Theorem 28.23, equation (46), and proof of Theorem 28.23 (pp. 656, 657, 658)

In Theorem 28.23 distinguish the off-block symbol from all marks and use a Borel isomorphism from $`S\times[0,1]`$ so that its first inverse coordinate recovers the mark. If $`I`$ is empty, assume that $`S`$ is not.

**Checked in Lean:** [`Kallenberg.isSymmetricMarkedPartition_iff_exists_extension`](../Kallenberg/Exchangeability/RandomPartitions.lean).

### Theorem 29.5 (ii) (pp. 664, 665)

The exceptional null set can be chosen independently of $`f`$ only for suitable versions of the stochastic integrals $`\int_0^t f'_-(X)\,dX`$, for example those defined by the formula itself. For arbitrary versions, (ii) holds outside a null set which may depend on $`f`$.

### Statement and proof of Lemma 29.10, especially (ii)–(iii) (pp. 668, 669)

Separate the absorbing case in Lemma 29.10 by assigning zero excursion measure. For a nonabsorbing process with perfect return-set closure, finite excursion activity corresponds to positive initial holding time.

**Checked in Lean:** [`Kallenberg.exists_isExcursionLaw`](../Kallenberg/LocalTime/ExcursionIntensity.lean), [`Kallenberg.isFiniteMeasure_iff_ae_returnTime_pos`](../Kallenberg/LocalTime/ExcursionIntensity.lean).

### Paragraph immediately following Proposition 29.12 (ii) and final paragraph of the proof of Proposition 29.12 (i) (p. 671)

In Proposition 29.12 arbitrary prescribed masses need not admit nested realizing sets for an atomic excursion measure. Use the Poisson maximal inequality directly and restrict the length-count consequence to infinite excursion activity.

### Theorem 29.25, formula (16) (p. 682)

Read the equivalence up to indistinguishability: A has a CAF version iff it has the local-time mixture representation. Alternatively, assume A progressive when asserting that A itself is a CAF.

**Checked in Lean:** [`Kallenberg.exists_indistinguishable_zero_not_isContinuousPathAdditiveFunctional`](../Kallenberg/LocalTime/AdditivityCounterexample.lean).

### Theorem 30.1, Lemma 30.2 and Theorem 30.3 (pp. 686, 687)

In Theorem 30.1, assume in addition that, for every $`n`$, the sum $`\sum_j\xi_{nj}`$ is a.s. locally finite, so that it is a point process. This does not follow from the other hypotheses, nor from (i) and (ii). On $`S=\mathbb R`$, let $`\xi_{nj}=\delta_n`$ for all $`n,j\in\mathbb N`$. Any bounded set $`B`$ satisfies $`\xi_{nj}B=0`$ for all $`j`$ once $`n`$ is large, so $`(\xi_{nj})`$ is a null array and (i) and (ii) hold with $`\lambda=0`$, but $`\sum_j\xi_{nj}\{n\}=\infty`$ for every $`n`$. In Lemma 30.2 the same assumption makes all the sums random measures; the relation $`\sim`$ itself, which involves only convergent subsequences, does not need it. In Theorem 30.3 it holds automatically if, as in Chapter 23, the sums in (i) are understood to be locally finite measures. If they may be infinite on bounded sets for small $`n`$, the convergence in total variation on each bounded set still holds.

**Checked in Lean:** [`Kallenberg.exists_isNullRandomMeasureArray_ae_not_isBoundedlyFinite_sum`](../Kallenberg/ParticleSystems/PoissonSuperpositions.lean), [`Kallenberg.tendstoInLawVague_sum_iff_of_isPoissonProcess`](../Kallenberg/ParticleSystems/PoissonSuperpositions.lean), [`Kallenberg.subseqEquivInLawVague_sum_of_isCompoundPoissonRandomMeasure`](../Kallenberg/ParticleSystems/PoissonSuperpositions.lean), [`Kallenberg.tendstoInLawLocalTotalVariation_sum_of_isPoissonProcess`](../Kallenberg/ParticleSystems/PoissonSuperpositions.lean).

### Definition of lattice type immediately before Theorem 30.14 and proof of the sufficiency implication in Theorem 30.14 (i) (pp. 694, 695)

In Theorem 30.14 define lattice type using a proper closed subgroup and discard the reduction to a bounded nonlattice component, which need not exist. Binomial cancellation between equal-mass neighborhood components followed by closure of the invariant translation subgroup proves sufficiency.

**Checked in Lean:** [`Kallenberg.exists_addSubgroup_ne_top_and_isWeaklyAsymptoticallyInvariant_convPower`](../Kallenberg/ParticleSystems/InvariantScattering.lean), [`Kallenberg.isWeaklyAsymptoticallyInvariant_convPower_iff_isNonLattice`](../Kallenberg/ParticleSystems/InvariantScattering.lean).

### Before Corollary 30.15, Corollary 30.16 (iii), and before Theorem 30.17 (pp. 696, 697)

Before Corollary 30.15 and before Theorem 30.17 (and in Corollary 30.16 (iii)), the space-time trajectories of particles moving with independent constant velocities of law $`\mu`$ need not form a locally finite line process in $`\mathbb{R}^{d+1}`$ without a velocity moment assumption: for $`d=1`$, a unit-rate Poisson process with independent standard Cauchy velocities has a.s. infinitely many lines meeting $`[-1,1]\times[0,1]`$. When $`\bar{\xi} \lt \infty`$ a.s., a finite first moment $`\int |v|\,\mu(dv) \lt \infty`$ suffices for local finiteness.

### Remark after Theorem 30.20 (p. 702)

In the remark after Theorem 30.20, condition (i) is equivalent to uniform integrability of $`(\xi_n B)`$ for every bounded Borel set $`B\in\mathcal{B}^d`$, not for every $`B\in\mathcal{B}^d`$: for the critical identity cluster kernel $`\nu_s=\delta_{\delta_s}`$ and a homogeneous unit-rate Poisson initial process $`\xi`$, condition (i) holds whereas $`\xi_n(\mathbb{R}^d)=\infty`$ a.s. for all $`n`$.

**Checked in Lean:** [`Kallenberg.isStableCluster_iff_tendsto_iSup_lintegral`](../Kallenberg/ParticleSystems/ClusterStability.lean).

### Lemma 30.24 (pp. 705, 706)

The reduced spatial Palm recursion must shift the descendants of the other branches by the negative selected-descendant displacement. Sample this displacement jointly with its centered reduced cluster.

**Checked in Lean:** [`Kallenberg.exists_reducedPalmLaw_ne_conv`](../Kallenberg/ParticleSystems/PalmTrees.lean), [`Kallenberg.reducedPalmLaw_clusterIterate_add`](../Kallenberg/ParticleSystems/PalmTrees.lean).

### Theorem 31.1, final paragraph before Theorem 31.2, Theorem 31.2 (ii), and opening of the proof of Theorem 31.3 (i) (pp. 710, 711, 712)

In Theorem 31.1 assume that $`T`$ is Borel, as in Theorem 3.4, on which the proof rests. Before Theorem 31.2 and in part (ii) of that theorem, assume $`P\{\xi\ne0\} \gt 0`$ when asserting $`E\xi\sim\lambda`$ and choosing Haar measure as the equivalent supporting measure. For the zero process take the zero Campbell measure and zero supporting measure. Extend (1) to $`0 \lt \lambda B \lt \infty`$ by dividing its right side by $`\lambda B`$, and use this version in the proof of 31.3 (i).

**Checked in Lean:** [`Kallenberg.exists_isEquivariant_isPalmKernel_haar_and_lintegral_eq`](../Kallenberg/PalmMeasures/StationaryDisintegration.lean), [`Kallenberg.exists_isSupportingMeasure_and_isPalmKernel`](../Kallenberg/PalmMeasures/StationaryDisintegration.lean), [`Kallenberg.exists_isMarkovKernel_and_isPalmKernel_intensity`](../Kallenberg/PalmMeasures/StationaryDisintegration.lean).

### Palm-version definition before Theorem 31.3, first sentence of the proof of Theorem 31.5 (i), and ergodic comparison before Theorem 31.6 (pp. 711, 714, 716)

With Lebesgue supporting measure in Theorem 31.2 (ii), the ordinary Palm measure $`\mathcal{L}(\eta\Vert\xi)_0`$ has total mass $`E\xi[0,1]^d`$, whereas the modified Palm distribution $`\bar{\mathcal{L}}(\eta\Vert\xi)_0`$ has mass $`1`$ (for example, the randomly shifted lattice of spacing $`1/2`$ on $`\mathbb{R}`$ is ergodic with $`\mathcal{L}(\xi\Vert\xi)_0`$ of mass $`2`$ and $`\bar{\mathcal{L}}(\xi\Vert\xi)_0`$ of mass $`1`$). Before Theorem 31.3, at the start of the proof of Theorem 31.5 (i), and in the ergodic comparison before Theorem 31.6, $`\mathcal{L}(\cdot\Vert\xi)_0`$ should be replaced by the normalized Palm distribution $`\hat{\mathcal{L}}(\cdot\Vert\xi)_0`$ (assuming $`0 \lt E\xi[0,1]^d \lt \infty`$).

### Theorem 31.4 (pp. 712, 713)

Restrict the correspondence with $`\tilde E t_1(\tilde\xi)=1`$ to time-stationary probability laws. For $`\sigma`$-finite pseudo-laws, assume that $`\xi`$ has infinitely many points on both sides of 0, and replace the condition $`\tilde E t_1(\tilde\xi)=1`$ by the identity between the total mass of the law of $`\zeta`$ and $`\tilde E t_1(\tilde\xi)`$.

**Checked in Lean:** [`Kallenberg.exists_isTimeStationaryLaw_lintegral_orderedPoint_timeToCycle_eq_two`](../Kallenberg/PalmMeasures/PalmInversion.lean), [`Kallenberg.bijOn_timeToCycle_and_invOn_cycleToTime`](../Kallenberg/PalmMeasures/PalmInversion.lean), [`Kallenberg.bijOn_timeToCycle_and_invOn_cycleToTime_sigmaFinite`](../Kallenberg/PalmMeasures/PalmInversion.lean).

### Statement of Theorem 31.5 and opening of its proof of (i) (p. 714)

Assume $`0 \lt E\xi[0,1]^d \lt \infty`$, and in (iii) let $`f`$ be defined on $`T`$. In the proof of (i), replace the asserted equivalence by $`x\in B_n\Rightarrow(\theta_x\tilde\xi)B_n \gt 0`$, which suffices for the displayed lower bound.

**Checked in Lean:** [`Kallenberg.tendsto_measure_apply_eq_one_div_and_measure_apply_pos_div`](../Kallenberg/PalmMeasures/PalmInversion.lean).

### Definition of averages before Theorem 31.6, Theorem 31.6 (ii), proof of Lemma 31.7, and Theorem 31.8 (ii), with the proofs of both theorems (pp. 715, 716, 717, 718)

The averages are defined on p. 715 with $`\theta_x`$. For a random measure $`p\xi`$, in Theorems 31.6 (ii) and 31.8 (ii), in their proofs and in the formulas between them, read instead $`\bar f_{p\xi}(\eta)=(\xi p)^{-1}\int f(\theta_{-x}\eta)p(x)\xi(dx)`$, also for $`p=p_n`$, with $`0/0=0`$. Formula (4) in the proof of Theorem 31.6 and the integral for $`\xi_fp_n`$ in the proof of Theorem 31.8 (ii) already have the correct sign. The averages with respect to the measures $`\mu_n`$ keep $`\theta_x`$. In the coupling proof of Lemma 31.7, test invariant sets on the pair $`(\xi,\eta)`$, shifting both coordinates. In the integrability calculation in the proof of Theorem 31.8 (ii), replace $`\mathcal I_{X,\xi}`$ by $`\mathcal I_{\xi,\eta}`$.

**Checked in Lean:** [`Kallenberg.exists_not_tendstoInMeasure_average_vadd_point`](../Kallenberg/PalmMeasures/PalmAverages.lean), [`Kallenberg.exists_not_tendsto_etvDist_average_vadd_point`](../Kallenberg/PalmMeasures/PalmVariation.lean).

### Theorem 31.6 (pp. 716, 717)

In Theorem 31.6, assume that the pair $`(\xi,\eta)`$ is jointly ergodic. Without ergodicity, replace the two expectations by conditional expectations given the joint invariant $`\sigma`$-field, evaluated at the averaging pair. Theorem 31.8 needs no ergodicity.

**Checked in Lean:** [`Kallenberg.exists_not_tendstoInMeasure_average_integral`](../Kallenberg/PalmMeasures/PalmAverages.lean).

### Theorem 31.9 (ii) (pp. 718, 719)

Replace the single-point Palm target by the intensity-averaged Palm law over the cell, or equivalently use the intensity-sampled one-point law, while adding the finite-intensity-cell hypothesis needed for (i).

**Checked in Lean:** [`Kallenberg.etvDist_cond_palmKernel_dirac_eq_two`](../Kallenberg/PalmMeasures/LocalPalmApproximation.lean).

### Theorem 31.9 (i), (iii) (pp. 718, 719)

Require almost every point to lie in a dissection cell of finite intensity, after which its subsequent branch cells are finite. For (iii), additionally require such a cell of finite weighted intensity.

**Checked in Lean:** [`Kallenberg.exists_measure_apply_pos_div_intensity_eq_zero`](../Kallenberg/PalmMeasures/LocalPalmApproximation.lean), [`Kallenberg.exists_lintegral_cond_eq_top_and_palmKernel_lt_top`](../Kallenberg/PalmMeasures/LocalPalmApproximation.lean).

### Theorem 31.10 and its introduction (p. 720)

In Theorem 31.10, $`\lambda`$ should be called the base measure of the Palm disintegration, not a supporting measure. It is a supporting measure precisely when $`\lambda = 0`$ or the mixing variable ($`\rho`$ or $`\kappa`$, respectively) has a strictly positive, possibly infinite, mean.

**Checked in Lean:** [`Kallenberg.exists_isMixedPoissonProcess_and_not_isSupportingMeasure`](../Kallenberg/PalmMeasures/MixedProcessIntensities.lean), [`Kallenberg.exists_isMixedBinomialProcess_and_not_isSupportingMeasure`](../Kallenberg/PalmMeasures/MixedProcessIntensities.lean), [`Kallenberg.isSupportingMeasure_iff_of_isMixedPoissonProcess`](../Kallenberg/PalmMeasures/MixedProcessIntensities.lean), [`Kallenberg.isSupportingMeasure_iff_of_isMixedBinomialProcess`](../Kallenberg/PalmMeasures/MixedProcessIntensities.lean).

### Theorem 31.15 (i), Corollary 31.16 and disintegration under simplicity (pp. 725, 726, 727, 728, 729)

In Theorem 31.15 (i) allow test functions on all locally finite configurations, and cite Lemma 31.14 (ii) and (iii) in Corollary 31.16. For full disintegration under simplicity and $`(\Sigma)`$, cover finite deletions by countably many sets isolating them from the residual configuration.

**Checked in Lean:** [`Kallenberg.lintegral_gibbsKernel_add_eq`](../Kallenberg/PalmMeasures/GibbsKernels.lean).

### Text before Proposition 31.19 (pp. 728, 729)

Before Proposition 31.19, when $`\xi S \lt \infty`$ a.s., symmetry of the compound Campbell measure implies only that the reduced Palm and Gibbs kernels are proportional (agreeing up to normalization), not equal in general: for $`\xi=Z\delta_a`$ with $`Z\sim\mathrm{Bernoulli}(p)`$, $`0 \lt p \lt 1`$, the probability-normalized reduced Palm kernel satisfies $`Q(0,\{0\})=1-p`$ whereas $`G(0,\{0\})=1`$, as reflected by the rescaling in Proposition 31.19.

### Theorem 33.9 (i) (p. 759)

In Theorem 33.9 (i), the measure is unique once every finite absorbing end point is given infinite mass. Without this convention it is unique only on the interior of $`I`$ and at the reflecting end points.

**Checked in Lean:** [`Kallenberg.exists_isTimeChangeMeasure_ne`](../Kallenberg/OneDimensionalDiffusions/ClockLaws.lean), [`Kallenberg.existsUnique_isSpeedMeasure`](../Kallenberg/OneDimensionalDiffusions/Speed.lean), [`Kallenberg.measure_eq_of_isTimeChangeMeasure`](../Kallenberg/OneDimensionalDiffusions/Speed.lean).

### Theorem 33.9 (ii) (p. 759)

In Theorem 33.9 (ii), assume also that the measure has a finite first moment of the distance to each finite end point in I near that point, and that the extended measure has infinite mass in every neighborhood of each finite end point outside I.

**Checked in Lean:** [`Kallenberg.existsUnique_isRegularDiffusion_of_measure`](../Kallenberg/OneDimensionalDiffusions/ClockLaws.lean).

### Lemma 33.18, and definition of null recurrence before Theorem 33.15 (pp. 766, 768)

In Lemma 33.18, assume that $`X`$ is on a natural scale. Alternatively, define null recurrence by $`P_x\{X_t \in K\} \to 0`$ for every compact $`K`$ in $`I`$.

**Checked in Lean:** [`Kallenberg.exists_isRecurrentDiffusion_forall_not_isInvariantDiffusionLaw`](../Kallenberg/OneDimensionalDiffusions/Recurrence.lean).

### Theorem 34.1 (i) (p. 772)

Since $`u`$ need not take values in the domain of the generator, $`A`$ acts on $`u`$ as the differential operator (17) of Theorem 17.24. One must then assume that $`X`$ does not explode: a.s., $`|X|`$ is bounded on $`[0,t]\cap[0,\zeta)`$ for every $`t \gt 0`$. For $`d=1`$, let $`X`$ follow the flow of $`x^3\,d/dx`$, which leaves $`x\neq0`$ for infinity in the time $`1/(2x^2)`$. Then $`u(t,x)=g(t-1/(2x^2))`$ for $`x\neq0`$, $`u(t,0)=0`$, with $`g(s)=e^{-1/s}`$ for $`s \gt 0`$ and $`g(s)=0`$ for $`s\le0`$, is a bounded solution to (2) of class $`C^{1,2}`$ with $`v=f=0`$, and it is not zero.

**Checked in Lean:** [`Kallenberg.exists_isCauchySolutionOn_ne_feynmanKacTransition`](../Kallenberg/PotentialTheory/FeynmanKac.lean), [`Kallenberg.eq_feynmanKacTransition_of_isCauchySolutionOn`](../Kallenberg/PotentialTheory/FeynmanKac.lean).

### Remark on the heat equation after the proof of Theorem 34.1 (p. 773)

For $`f\in C_b`$, the function $`T_hf`$ need not belong to $`C_0`$ (take $`f=1`$), so Theorem 17.6 does not apply to it. Differentiate the Gaussian density under the integral sign instead.

### Theorem 34.2 (pp. 773, 774)

In Theorem 34.2, the condition (i) must hold for every $`f`$ in $`C_0^\infty(\mathbb R^d)`$, not for one fixed $`f`$: for every such $`f`$ there is an $`\varepsilon \gt 0`$ such that equation (1) has a bounded solution on $`[0, \varepsilon] \times \mathbb R^d`$. For a single $`f`$ the implication fails, for example for $`d = 1`$, $`\sigma = 1`$ on $`0 \lt |x| \lt 1`$ and $`\sigma = 0`$ elsewhere, $`b = 0`$, and $`f = 1`$ near $`[-1, 1]`$.

**Checked in Lean:** [`Kallenberg.exists_isCauchySolutionOn_and_not_uniquenessInLaw`](../Kallenberg/PotentialTheory/CauchyUniqueness.lean), [`Kallenberg.uniquenessInLaw_of_forall_exists_isCauchySolutionOn`](../Kallenberg/PotentialTheory/CauchyUniqueness.lean).

### Lemma 34.4 (p. 775)

Require $`0 \lt c \lt |a|`$ in the general cone lemma. Treat the endpoint ray separately, where it is valid only in dimension at most two.

**Checked in Lean:** [`Kallenberg.exists_not_isRegularBoundaryPoint_of_ray`](../Kallenberg/PotentialTheory/DirichletProblem.lean), [`Kallenberg.isRegularBoundaryPoint_of_sphericalCone`](../Kallenberg/PotentialTheory/DirichletProblem.lean), [`Kallenberg.isRegularBoundaryPoint_of_ray_of_le_two`](../Kallenberg/PotentialTheory/DirichletProblem.lean).

### Definition of the extended hitting and quitting kernels before Theorem 34.19 and proof of Corollary 34.20 (pp. 787, 788)

The quitting times preceding Theorem 34.19 are generally not stopping times. Construct successive entrances after exits from the smaller domain and bound the expected excursion count by occupation in a compact neighborhood of the conductor.

### Remark before Theorem 34.24 (definition of superharmonic functions) (p. 791)

Before Theorem 34.24, restrict the sufficiency of testing small balls to lower semicontinuous functions. On $`\mathbb R^2`$ the function $`1 + 1_{|y|=1}`$ satisfies every spherical mean inequality of radius less than one but fails at radius one about the origin.

**Checked in Lean:** [`Kallenberg.isSuperharmonicOn_of_lintegral_sphereUniform_le_of_lt`](../Kallenberg/PotentialTheory/SphereMeans.lean), [`Kallenberg.exists_not_isSuperharmonicOn_of_lintegral_sphereUniform_le_of_lt`](../Kallenberg/PotentialTheory/SphereMeans.lean).

### Definitions of forms and push-forward before (1), and first identity following (1), before Theorem 35.1 (p. 802)

A smooth map $`\varphi`$ sends a vector field on $`S`$ to a section of $`\varphi^*TS'`$ along $`\varphi`$, which need not descend to a field on $`S'`$. Define forms as cotangent tensor sections and insert $`\otimes`$ between the two pulled-back forms in the tensor identity.

### Lemma 35.3 (ii) and Corollary 35.17 (ii) (pp. 805, 806, 817)

In Lemma 35.3 (ii) and Corollary 35.17 (ii), the drift of the projection contains a further term, which comes from the Itô form of the projection equation and depends on the covariation of $`X`$ and on the curvature of $`S`$. It vanishes when $`X`$ is isotropic, so (iii) and (iv) are not affected, but not in general: for $`S`$ the unit circle in $`\mathbb R^2`$ and $`X = (W, 0)`$ with $`W`$ a real Brownian motion, the angle $`\theta`$ of the projection has drift $`(1/2) \sin\theta \cos\theta \, dt`$, so the projection started at $`\theta=\pi/4`$ is not a martingale in $`S`$ although $`X`$ is one in $`\mathbb R^2`$ (proved in Lean).

**Correction.** The projection $`\hat X`$ of a continuous local martingale $`X`$ has in $`S`$, before its lifetime, the drift $`\frac12\sum_{i,j}P(\hat X)\{(\partial_{Pe_i}P)(\hat X)\,e_j\}\,d[X^i,X^j]`$, where $`P(x)`$ is the orthogonal projection onto $`T_xS`$ and $`\partial_{Pe_i}`$ is the derivative in the direction of the tangent vector $`P(x)e_i`$. The process $`\hat X`$ is a martingale in $`S`$ before its lifetime exactly when this drift vanishes, that is, when its pairing with $`df`$ vanishes for every smooth function $`f`$ on $`S`$ (proved in Lean). In Corollary 35.17 (ii) the same term, with the diffusion rates of $`X`$ in place of the brackets, is added to the tangential projection of the drift (proved in Lean).

**Checked in Lean:** [`Kallenberg.exists_isMaximalProjection_and_not_isConnectionMartingale`](../Kallenberg/StochasticGeometry/ProjectedCharacteristics.lean), [`Kallenberg.IsStratonovichProjectionBefore.exists_covariation_of_isContinuousLocalMartingale`](../Kallenberg/StochasticGeometry/ProjectedCharacteristics.lean), [`Kallenberg.IsStratonovichProjectionBefore.exists_isLocalDriftBefore`](../Kallenberg/StochasticGeometry/ProjectedCharacteristics.lean).

### Lemma 35.3 (ii) and its proof, and Corollary 35.17 (ii) (pp. 806, 817)

In Lemma 35.3 (ii) and Corollary 35.17 (ii), account for the tangential Stratonovich correction, which can be nonzero for anisotropic driving noise. Use projected covariance $`PCP^T`$ and restrict projection assertions to the maximal lifetime.

**Checked in Lean:** [`Kallenberg.IsStratonovichProjectionBefore.exists_isLocalDriftBefore`](../Kallenberg/StochasticGeometry/ProjectedCharacteristics.lean), [`Kallenberg.IsStratonovichProjectionBefore.exists_isLocalDiffusionRateBefore`](../Kallenberg/StochasticGeometry/ProjectedCharacteristics.lean), [`Kallenberg.IsStratonovichProjectionBefore.isSemimartingaleCovariation`](../Kallenberg/StochasticGeometry/ProjectedCharacteristics.lean).

### Proof of Theorem 35.5, proof of Theorem 35.6 (i) $`\Rightarrow`$ (ii), Theorem 35.7, and proof of Theorem 35.8 (ii), converse direction (pp. 808, 809, 810)

In the last display of the proof of Theorem 35.5 replace the final minus sign by a plus sign. In Theorem 35.6 shrink the chart and use a cutoff to obtain the smooth extension to $`\mathbb R^n`$. In Theorem 35.7, let $`U`$ be the domain of the chosen local coordinates and suppose $`X_0\in U`$ almost surely. The three conditions are equivalent on $`[0,\zeta)`$ for any almost surely positive announced lifetime $`\zeta`$ before which $`X`$ remains in $`U`$, in particular for the first exit time from $`U`$. Interpret the coordinate identities and covariations by stopping at times announcing $`\zeta`$. In Theorem 35.8 write $`A=H\cdot C`$, with $`H=(dA^i/dC)_i`$, and impose $`H_t\perp T_{X_t}S`$ for $`C`$-almost every $`t`$, modifying $`H`$ on a $`C`$-null set to obtain orthogonality everywhere.

### Theorem 35.13 (ii) (p. 813)

In Theorem 35.13 (ii), for every geodesic $`\gamma\colon I \to S`$, the composite $`f\circ\gamma`$ should be convex on $`I`$.

**Correction.** The equivalence holds for geodesics on their interval of definition (proved in Lean: [`Kallenberg.HessianConnection.isConvex_tfae`](../Kallenberg/StochasticGeometry/GeodesicsAndConvexity.lean)).

**Checked in Lean:** [`Kallenberg.exists_forall_isGeodesicOn_univ_convexOn_not_isConvex`](../Kallenberg/StochasticGeometry/GeodesicsAndConvexity.lean).

### Theorem 35.15 (i)–(ii) and Theorem 35.16 (ii), statement and proof (pp. 814, 815, 816)

In Theorem 35.15 specify uniqueness of $`A`$ and $`C`$ modulo $`\lambda\otimes P`$-null sets. In Theorem 35.16 (ii) state that the ambient covariance is the pushforward of the intrinsic covariance under $`d\varphi`$. For an ambient bilinear form $`b`$, use $`b[\varphi\circ X]=(\varphi^{*2}b)[X]`$, with $`\varphi^{*2}b`$ the restriction to tangent vectors along the embedding.

### Remark after Theorem 35.15 (p. 815)

In the remark after Theorem 35.15, for fixed $`X`$ the evaluation map $`f\mapsto f(X)`$ is linear in $`f`$, just as $`f\mapsto\nabla f[X]`$ is; what makes Theorem 35.15 (i) nontrivial is instead that the second-order chain-rule terms of $`f(X)`$ and $`\frac{1}{2}\nabla f[X]`$ cancel so that the drift defines a derivation (random tangent vector).

### Corollary 35.18 (ii) and Theorem 35.19 (pp. 817, 818)

In Corollary 35.18 (ii), smooth rates determine in law a unique maximal diffusion, defined up to its explosion time; it need not be a Feller process. On a compact manifold it is defined for all times and is Feller. In Theorem 35.19, where $`X`$ is defined for all times, the diffusion in (iii) may explode from other starting points, and its generator is understood on smooth functions with compact support.

**Checked in Lean:** [`Kallenberg.exists_smooth_rates_not_isFellerFamily`](../Kallenberg/StochasticGeometry/DeterministicDiffusions.lean).

### Proof of Lemma 35.20 (ii), definition of normal coordinates immediately before Theorem 35.21, and proof of Theorem 35.21 (iii) (pp. 819, 820)

Coordinate vector fields need not be local gradients. Derive 35.21 (iii) by expanding the Lie derivative in coordinates, and interpret normal coordinates using the metric geodesics. In the proof of Lemma 35.20 (ii), replace “for any curve $`\gamma`$ in $`S`$” by “for any smooth curve $`\gamma`$ in $`S'`$”, with $`\varphi\circ\gamma`$ understood when computing the ambient speed.

### Theorem 35.22 (iii) (p. 821)

In Theorem 35.22 (iii), take $`B`$ to be a Brownian motion with its maximal lifetime, defined on a suitable extension of the probability space, with $`T_t`$ smaller than that lifetime for every $`t`$. On a compact manifold the lifetime is infinite.

**Checked in Lean:** [`Kallenberg.isIsotropicMartingale_const_and_not_isManifoldBrownianMotion`](../Kallenberg/StochasticGeometry/BrownianTests.lean).

### Theorem 35.24 (ii), and proof of (i) $`\Rightarrow`$ (iii) (pp. 822, 823)

In Theorem 35.24 (ii), let $`B`$ be a Brownian motion with a positive lifetime announced by optional times, starting from any point. In the proof of (i) $`\Rightarrow`$ (iii), replace $`\rho[M]`$ by $`n^{-1} \rho[M]`$, with $`n = \dim S`$, in the first two lines of the display.

**Checked in Lean:** [`Kallenberg.not_isHarmonicMap_and_forall_isManifoldBrownianMotion`](../Kallenberg/StochasticGeometry/BrownianTests.lean).

### Theorem 35.25 (pp. 823, 824)

In Theorem 35.25 (i), require the left increment $`X_s^{-1} X_t`$ to be independent of $`F_s`$, for the filtration $`F`$ used to define the local rates $`A`$ and $`C`$. The equalities in (ii) hold almost everywhere for $`P \times dt`$.

**Checked in Lean:** [`Kallenberg.exists_isContinuousLeftLevyProcess_induced_and_not_isLeftInvariantVectorField`](../Kallenberg/StochasticGeometry/InvariantDiffusions.lean), [`Kallenberg.isContinuousLeftLevyProcess_iff_exists_isLeftInvariant`](../Kallenberg/StochasticGeometry/InvariantDiffusions.lean).

### Corollary A1.3 (p. 828)

Corollary A1.3 (remark): the corollary uses the standing randomization convention stated before Theorem 8.17. Its conclusion holds on a space carrying a uniform variable independent of the conditioning $`\sigma`$-field and the represented random element jointly, hence always after an extension of the probability space. Without the convention it can fail on the original space, even with two equiprobable points.

**Checked in Lean:** [`Kallenberg.exists_conditioning_representation`](../Kallenberg/Conditioning/Representation.lean), [`Kallenberg.exists_extension_conditioning_representation`](../Kallenberg/Conditioning/Representation.lean), [`Kallenberg.exists_not_conditioning_representation`](../Kallenberg/Conditioning/Representation.lean).

### Definition of clustering before Lemma A2.1 and paragraph on sequential compactness immediately after Lemma A2.2 (p. 830)

In Appendix A2 restrict the identification of sequence cluster points with subsequential limits to first-countable spaces, including metric spaces. Apply the same restriction to the sequential compactness gloss.

### Corollary A3.2 (ii) (p. 832)

Assume that the disjoint convex sets $`M`$ and $`N`$ are both nonempty. For $`M=\emptyset`$ and $`N=\mathbf R^d`$ the statement fails, since a linear functional $`f\ne0`$ is unbounded above and below on $`\mathbf R^d`$, so that no hyper-plane has $`\mathbf R^d`$ on one side.

**Checked in Lean:** [`Kallenberg.not_convexSeparationWithoutNonempty`](../Kallenberg/Counterexamples/Measure.lean).

### Lemma A3.5 (ii) (p. 833)

Replace $`\mathcal T_w^*=\mathcal T_w=\mathcal T_n`$ by $`\mathcal T_w^*=\mathcal T_w`$. The weak and norm topologies on $`X^*`$ agree only when $`X`$ has finite dimension: in the reflexive space $`l^2`$, the unit vectors $`(0,\dots,0,1,0,\dots)`$ tend weakly to 0 but have norm 1.

**Checked in Lean:** [`Kallenberg.not_forall_isReflexive_dualTopologies_eq`](../Kallenberg/Appendix/HilbertOperators.lean).

### Lemma A3.8 (iv) (pp. 833, 834, 835)

The space $`L^2(\mu)`$ need not be separable for a general $`\sigma`$-finite measure $`\mu`$ with infinite support. For example, if $`\mu`$ is the distribution of an uncountable family of independent random variables $`\xi_i`$ with $`P\{\xi_i=\pm1\}=\frac12`$, the coordinate functions form an uncountable ortho-normal system in $`L^2(\mu)`$. In (iv), assume in addition that the $`\sigma`$-field of the underlying space is countably generated and contains all singletons, or that $`L^2(\mu)`$ is separable and of infinite dimension.

**Checked in Lean:** [`Kallenberg.exists_isProbabilityMeasure_isEmpty_l2_linearIsometryEquiv_Lp`](../Kallenberg/Appendix/HilbertOperators.lean).

### Appendix A4, Hilbert-space adjoint paragraph immediately after Theorem A4.3 (p. 836)

In Appendix A4 the adjoint operation is an isometry of the bounded-operator space $`B_H`$, conjugate-linear in the complex case.

### Lemma A4.4 (ii) (p. 837)

Replace '$`U`$ is an isometry on $`H`$' by '$`U`$ is an isometry of $`H`$ onto itself'. An isometry need not be surjective: the shift $`U(x_1,x_2,\dots)=(0,x_1,x_2,\dots)`$ on $`l^2`$ preserves norms and satisfies $`U^*U=I`$, but $`UU^*\ne I`$.

**Checked in Lean:** [`Kallenberg.not_unitaryIffIsometryWithoutSurjectivity`](../Kallenberg/Counterexamples/Measure.lean).

### Lemma A4.11 (p. 838)

Assume that $`A`$ is defined on the whole space $`X`$, that is, $`\mathcal D=X`$. For the operators with domain $`\mathcal D\subset X`$ introduced just before the lemma, both implications fail: the zero operator on a dense, proper subspace of $`l^2`$ is bounded but not closed, and the operator $`(x_n)\mapsto(n\,x_n)`$ with domain $`\{x\in l^2;\,\sum_nn^2x_n^2 \lt \infty\}`$ is closed but not bounded.

**Checked in Lean:** [`Kallenberg.not_boundedIffClosedGraphOnArbitraryDomain`](../Kallenberg/Counterexamples/Measure.lean).

### Appendix A5, footnote 18 (p. 841)

Footnote 18 requires a proper compatible metric, or boundedness defined by relative compactness. On the bounded infinite discrete space, escaping unit masses converge against compactly supported tests but fail the constant-one test.

### Lemma A6.5 (ii) (p. 846)

Assume that $`0 \lt r_B \lt \infty`$, where $`r_B`$ is the inner radius of $`B`$, the supremum of the radii of the open balls contained in $`B`$ (written $`r(B)`$ before Theorem 25.14). For $`B=\{0\}\subset\mathbb R`$ we have $`r_B=\lambda B=0`$ but $`\lambda(\partial_\varepsilon B)=2\varepsilon`$, and for $`B=[0,\infty)`$ the bound has the form $`0\cdot\infty`$. The application to Theorem 25.14 is not affected.

**Checked in Lean:** [`Kallenberg.exists_convex_not_volume_thickening_frontier_le_of_innerRadius`](../Kallenberg/ErgodicTheory/InnerRadius.lean), [`Kallenberg.volume_cthickening_frontier_le_of_convex_of_innerRadius`](../Kallenberg/ErgodicTheory/InnerRadius.lean).

### Lemma A7.1 (pp. 847, 848)

In A7.1 the global derivation represents a vector field whose evaluation gives a tangent vector. Use $`g(x)=0`$ in the locality argument and extend local coordinate functions by smooth cutoffs where needed.

### Definition of bilinear forms before Lemma A7.2 and justification of Lemma A7.2 (i)–(ii) (p. 848)

Bilinear forms are sections of the fiberwise dual of the tensor product of tangent spaces. The finite representations in A7.2 follow by taking the coordinate functions of a finite-dimensional Whitney immersion and its induced metric.

## Proofs

### Proof of Lemma 1.2 (pp. 11, 12)

In Lemma 1.2 the one-coordinate open cylinders form a subbase. Their finite intersections from countable factor bases form a countable base, so every open set belongs to the generated $`\sigma`$-field.

### Proof of Corollary 1.17, increasing case (p. 19)

Choose a countable measurable partition of $`S`$ in the stated $`\sigma`$-field $`\mathcal S`$, with each piece having finite measure under the preceding measure.

### Proof of Theorem 1.31 (i)–(iii) (p. 27)

In (i) handle zero and infinite input norms before normalizing. In (ii) handle these cases first and use $`\lvert f+g\rvert^p\le 2^{p-1}(\lvert f\rvert^p+\lvert g\rvert^p)`$ for $`p \gt 1`$ to justify division when the sum has positive norm. In (iii) use concavity of $`t^p`$ on $`[0,\infty)`$ to obtain subadditivity.

### Proof of Corollary 1.32 (p. 27)

In Corollary 1.32 justify the finite-norm reduction by truncating the absolute value of the integrand on increasing finite-measure rectangles and passing to the limit by monotone convergence.

### Proof of Theorem 2.5, final paragraph (p. 37)

In Theorem 2.5 apply finite additivity to the partition of $`I_n`$ into $`I_n\cap I`$ and the semiring pieces of $`I_n\setminus I`$. The difference itself need not belong to the semiring.

### Proof of Theorem 2.6, (ii) $`\Rightarrow`$ (i) (p. 37)

In Theorem 2.6 define $`\nu(C)=\mu((0,1]^d\times C)`$ and derive the rational-box formula by subdivision and translation. Apply uniqueness on bounded product windows before passing to arbitrary Borel rectangles.

### Proof of Theorem 2.8 (p. 39)

Before taking the supremum in Theorem 2.8, prove bounded range on each bounded piece by recursively discarding disjoint sets of absolute mass exceeding one if the range were unbounded. Combine the local Hahn decompositions along a disjoint bounded exhaustion.

### Proof of Lemma 2.17 (pp. 43, 44)

In Lemma 2.17 first apply the interval selection estimate to finite subfamilies or restrict centers and radii to bounded windows. Pass to the full family by increasing limits.

### Proof of Theorem 2.22 (i) (p. 48)

In Theorem 2.22 (i) the negative sum defining $`F_l(t)`$ for $`t\le0`$ must run over $`[t,0)`$. The other endpoint convention can destroy both required one-sided continuities.

### Proof of Lemma 3.1, (iii) $`\Rightarrow`$ (i) (p. 56)

In Lemma 3.1 apply the $`\lambda`$-system argument to evaluations on intersections with each bounded finite semiring union in an exhaustion. Then use monotone convergence.

### Proof of Corollary 3.5, and proof of Lemma 3.13, (i) $`\Rightarrow`$ (ii) (pp. 61, 70, 71)

In Corollary 3.5 choose a positive measurable weight making the rows of $`\mu`$ finite. Deduce finiteness of the weighted competitor rows almost everywhere from product domination, and replace $`B\in\mathcal S`$ by $`B\in\mathcal T`$. In the proof of Lemma 3.13 (whose hypotheses must also be strengthened, see the separate entry), the exceptional null set must not depend on $`f`$: when $`\mu`$ is $`\sigma`$-finite, use for each fixed $`r`$ a common positive measurable weight giving finite rows on both sides, and a countable determining class in $`\mathcal T`$, to obtain equality of the rows outside one $`\nu`$-null set.

### Proof of Lemma 3.17 (i) (p. 74)

In Lemma 3.17 (i) multiply the translation term for the uniform cube distribution by $`M=\sup_n\|\mu_n\|`$. The resulting error bound is $`2M\sqrt d\,r/h`$.

### Proof of Theorem 3.19 (ii) (pp. 76, 77)

In Theorem 3.19 (ii), replace the addition between the two approximation norms by equality and use the transported density $`f`$ composed with the inverse dilation. The modulus bound is $`m(a/t)`$, and the final translation is by $`r`$.

### Proof of Lemma 4.22, formula (9) (p. 94)

The set in (9) may be empty, for example when $`t=0`$ or when $`\mu(s,\cdot)=\delta_0`$. Add the convention that the supremum is taken in $`[0,1]`$, so that $`\sup\emptyset=0`$.

### Proof of Corollary 4.26 (p. 98)

The function $`F_a(x)=F(a,a\vee x]`$ may be unbounded, as when $`d=1`$ and $`F(a,x]=x-a`$ for $`x \gt a`$, and then no normalization makes it a distribution function. Instead fix $`a \lt b`$ and put $`H_{a,b}(x)=F(a,(a\vee x)\wedge b]`$, with componentwise minimum and zero increment on empty boxes. Use the corrected sign convention of Theorem 4.25, replacing $`F`$ by $`(-1)^dF`$ if its increments are given with the printed sign. When $`F(a,b] \gt 0`$, apply Theorem 4.25 to $`H_{a,b}/F(a,b]`$ and multiply the resulting probability measure by $`F(a,b]`$ to obtain $`\mu_{a,b}`$ on $`(a,b]`$. Take $`\mu_{a,b}=0`$ when $`F(a,b]=0`$. These measures agree on overlaps, since they give the prescribed increments on every subbox, and define $`\mu`$ along a countable sequence of boxes increasing to $`\mathbf R^d`$. The statement of the corollary is correct.

### Proof of Theorem 5.18, necessity, second paragraph (p. 112)

The proof says that the $`\tilde\eta_n`$ are bounded; what is needed to deduce $`\sum_n\mathrm{Var}(\tilde\eta_n) \lt \infty`$ from Theorem 5.17 is that they are uniformly bounded in $`n`$. This holds for the following reason, which should be added: the partial sums of $`\sum_n\xi_n`$ are tight, hence so are the $`\xi_n`$, and therefore their medians $`m_n`$ are bounded. Since $`m_n-c_n\to0`$, the $`c_n`$ are bounded as well, and $`|\eta_n|\le\sup_k|c_k|+1`$ for all $`n`$.

### Proof of Theorem 6.11 (pp. 133, 134)

The supremum norms of the first partial derivatives of $`\varphi^{*n}`$ are of order $`n^{-(d+1)/2}`$, not $`n^{-1-d/2}`$. Since $`p_h`$ has no first absolute moment, the claim for the normal distribution should be deduced instead from the uniform continuity of $`\varphi`$ and dominated convergence, after scaling by $`n^{1/2}`$. In the inversion formula replace $`e^{ixt}`$ by $`e^{-ixt}`$, and in the Taylor expansion replace $`\hat\mu_n(t)`$ by $`\hat\mu^n(t)`$. The expansion $`e^{-nt^2/2}\{1+nt^2o(1)\}`$ is not in general uniform in $`n`$ for $`t`$ in a fixed neighborhood of 0. Use instead that, for some $`a \gt 0`$ and all small $`\lvert t\rvert`$, $`\lvert\hat\mu^n(t)-\hat\nu^n(t)\rvert\le n\,\lvert\hat\mu(t)-\hat\nu(t)\rvert\,e^{-a(n-1)t^2}`$ with $`\hat\mu(t)-\hat\nu(t)=o(t^2)`$, and apply dominated convergence after the substitution $`t\mapsto n^{-1/2}t`$. The theorem is correct.

### Proof of Theorem 6.12 (p. 135)

In the display that proves (i), replace $`P\{f(\xi_{nj}) \gt g(\varepsilon)\}`$ by $`P\{f(\xi_{nj})\ge g(\varepsilon)\}`$. In the last paragraph, replace 'for all $`j`$ and $`k`$' by 'for all $`j`$ and $`n`$'. That paragraph treats only the sums $`\sum_j\xi_{nj}`$; for $`\sum_j\xi_{nj}^2`$, assume (i) and tightness, and put $`Y_{nj}=\xi_{nj}^21\{|\xi_{nj}|\le1\}`$. Tightness bounds the sums $`\sum_jEY_{nj}`$, and then (i) gives $`\sum_j\mathrm{Var}(Y_{nj})\to0`$, so that by Chebyshev's inequality every limit is degenerate.

### Proof of Theorem 6.18, necessity of (ii) (pp. 139, 140, 141)

The relation $`c_{n+1}\sim c_n`$ does not follow from Theorem 5.29 alone: that theorem allows the last summand to be dropped, and one then compares the limits of $`c_n^{-1}\sum_{k\le n}\tilde\xi_k`$ and $`c_{n+1}^{-1}\sum_{k\le n}\tilde\xi_k`$ by Exercise 5.19. The extension 'by monotonicity' from $`x=c_n`$ to general $`x`$ also needs this relation, since $`(c_n)`$ is not assumed to be monotone: for large $`x`$, choose $`n`$ with $`c_n\le x \lt c_{n+1}`$, so that $`x^2\tilde T(x)/\tilde L(x)\le(c_{n+1}/c_n)^2\,c_n^2\tilde T(c_n)/\tilde L(c_n)\to0`$.

### Proof of Theorem 6.20, choice of the set $`D`$ (p. 142)

The existence of a countable set $`D`$ such that $`F`$ is continuous on $`(D^c)^d`$ does not follow from the monotonicity of $`F`$ alone; it uses that the increments over rectangular boxes are non-negative. This property gives $`|F_n(x)-F_n(y)|\le\sum_i|F_n^i(x_i)-F_n^i(y_i)|`$, where $`F_n^1,\dots,F_n^d`$ are the marginal distribution functions of $`\mu_n`$. Choose the sub-sequence so that these also converge on $`\mathbf Q`$, and let $`D`$ contain the countably many discontinuity points of the $`d`$ limiting functions, defined as in (8).

### Proof of Proposition 7.2, opening paragraph and (iii) (pp. 149, 150)

The equivalence of $`\exp\{m_n\psi_n(u)\}`$ and $`\exp\{m_n(e^{\psi_n(u)}-1)\}`$ does not follow from (1) alone. For $`m_n=n^2`$ and $`\psi_n(1)=2\pi i/n`$, as for $`\xi_{n1}=2\pi/n`$, the former equals 1 at $`u=1`$ while the latter tends to $`e^{-2\pi^2}`$. Suppose that either sum converges in distribution, and write $`\varphi_n`$ for the characteristic function of $`\xi_{n1}`$. If the compound Poisson sum converges, Lemma 7.3 applied to its summands gives $`\exp\{\varphi_n(u)-1\}\to1`$, hence $`\varphi_n(u)\to1`$, so the original array is null in this case too. Near 0 the characteristic functions of the convergent sums are uniformly close to 1, and their continuous logarithms vanishing at 0 are uniformly bounded. Thus $`m_n\lvert\varphi_n(u)-1\rvert`$ is bounded there. The inequality $`\lvert z^k-1-k(z-1)\rvert\le k(k-1)(1-\mathrm{Re}\,z)`$ for $`\lvert z\rvert=1`$, integrated with $`z=e^{iux}`$, extends the bound to every $`u`$. Hence $`m_n\lvert\varphi_n(u)-1\rvert^2\to0`$, which gives the equivalence.

### Joint argument for Theorem 7.5, Corollary 7.6 and Theorem 7.7 (pp. 151, 152, 153, 154)

Establish construction and uniqueness of the characteristics, prove closure of the representable laws under weak limits without assuming representability of the limit, and supply the multidimensional positive case of Theorem 7.7 (iii) before invoking these conclusions.

### Proof of Theorem 7.7 (ii), representable case for $`d \gt 1`$, projected characteristics (pp. 153, 154)

In the projected drift formula of Theorem 7.7 use the intervals $`(0,k]`$ and $`(0,h]`$. Restrict the projected Lévy measure to the complement of zero.

### Proof of Lemma 7.8, representable case, (ii) and the finite-measure continuity argument in (i) (p. 153)

In Lemma 7.8 (ii) use the modified limiting measure and Laplace-transform tildes throughout. Apply the continuity theorem to finite measures by convergence of masses and normalization.

### Proof of Theorem 9.16 (i), finite-index reduction, also used in (ii) (p. 195)

In Theorem 9.16 first exhaust finite index sets at levels below $`r`$, then increase the levels to $`r`$, since a supremum need not be attained.

### Proof of Lemma 10.1 (i) and (iv) (p. 208)

In (i) replace $`\mathcal F_\sigma\cap\{\sigma \lt \tau\}\in\mathcal F_{\tau-}`$ by $`\mathcal F_\sigma\cap\{\sigma \lt \tau\}\subseteq\mathcal F_{\tau-}`$. In (iv) decompose each $`A\in\mathcal F_{\sigma_n}`$ into its traces on $`\{\sigma_n \lt \tau_k\}`$, $`k\le n`$, and its initial-field part on $`\bigcap_{k\le n}\{\tau_k=0\}`$. Conclude $`\mathcal F_{\sigma_n}\subseteq\bigvee_{k\le n}\mathcal F_{\tau_k-}`$.

### Proof of Theorem 10.17 (pp. 218, 219)

In Theorem 10.17 construct $`A`$ from the original atomic measure $`\xi`$ after removing its diffuse component. The positive jumps of the accessible component are contained in the enumerated predictable graphs, with equality unnecessary and generally false.

### Proof of Theorem 10.24 (iii) and (i)–(ii) (pp. 223, 224)

In Theorem 10.24 (iii) use the finite coincidence event $`\{\tau=\sigma \lt \infty\}`$ in the graph calculation and indicator bound. In the proof of (i)–(ii) use $`Z_{t-}`$ in the differential for $`Z`$ and $`Z_-`$ in its integral, retaining the current reciprocal value in (v).

### Proof of Proposition 10.25 (i) and proof of Corollary 10.26 (pp. 225, 226, 227)

Replace both references to (8) by references to the preceding identity $`\int_0^{t+}\int U\,d\eta=U_{t,x}-V_{t,x}=Y_t\int_0^{t+}\int V\,d\zeta`$. In Corollary 10.26 enumerate the positive jumps of the time marginal of $`\eta_i`$ and conclude $`\eta_i[\tau_j]=0`$. In the norm bound use $`V_j(\tau_j,\chi_j)`$, and replace “Lemma 10.25 (i)” by “Proposition 10.25 (i)”. For $`m=1`$ apply Proposition 10.25 (ii) directly, avoiding the maximal estimate at $`p_1=1`$.

### Proof of Proposition 11.8, first sentence (p. 239)

Replace $`\sigma\wedge n+\tau\circ\theta_{\sigma\wedge n}\uparrow\gamma`$ by $`\sigma\wedge n+\tau\circ\theta_{\sigma\wedge n}\to\gamma`$, and apply Lemma 9.3 to the lower limit of these times, using the right-continuity of the filtration. The convergence need not be monotone: let $`\sigma=2`$, and let $`\tau(x)=10`$ if $`x_0 \lt \frac32`$ and $`\tau(x)=0`$ otherwise. For the path $`x_t=t`$, the expression equals 11 for $`n=1`$ and 2 for $`n\ge2`$.

### Proof of Corollary 11.13, definition of $`\sigma`$ and the display that follows (pp. 242, 243)

Let $`\sigma`$ be the last $`s\in A`$ with $`(Y^s)^*_t \gt 2\varepsilon`$, and $`\sigma=\infty`$ if there is no such $`s`$. In the second line of the display, replace $`Y^s`$ by $`Y^\sigma`$. With this choice, the event $`\{\sigma=s\}`$ depends only on the $`Y^u`$ with $`u\in A`$, $`u\ge s`$, and is therefore independent of $`Y^r-Y^s=X^r-X^s`$, as the last inequality requires. For the first such $`s`$ this independence need not hold.

### Proof of Theorem 12.1 (p. 256)

In Theorem 12.1 include the initial occupation atom at zero in the expected occupation formula, equivalently starting both sums at $`m=0`$.

### Proof of Theorem 12.16 (pp. 266, 267)

In the proof of Theorem 12.16 (i) regard $`\rho`$ as a measure on $`\mathbb Z_+\times[0,\infty)`$, since $`\rho_0=\delta_0`$. In the proof of (ii) write $`\psi^+_n`$ for $`\psi^+`$ in the restriction statement and take the maximum over $`1\le k \lt n`$, with empty maximum $`-\infty`$.

### Proof of Corollary 12.20, first sentence (p. 270)

In the first sentence of the proof of Corollary 12.20, Propositions 12.14 and 12.15 give finite mean for the ladder times $`\tau_n`$ and the ladder-height increments $`H_{n+1} - H_n`$ (of mean $`\tilde m = m E\tau_1 \lt \infty`$), whereas the delayed ladder heights $`H_n = X_{\tau_n}`$ can have infinite mean whenever the ladder-height law $`\tilde\mu`$ has infinite second moment (so $`EX_0 = \infty`$). Only $`\tilde m \lt \infty`$ is needed to apply Theorem 12.19.

### Proof of Lemma 12.23 (p. 272)

In Lemma 12.23 bind the hitting index $`n`$ and dominate the translated occupation counts by the occupation of a fixed closed ball containing $`B-B`$, since the difference set need not be Borel.

### Proof of Theorem 12.21, infinite-mean case (p. 273)

In the infinite-mean proof of Theorem 12.21 the translated closed intervals have multiplicity at most two. Bound the weighted sum by two and use the same constant after Fatou's lemma to obtain the required vanishing limit.

### Proof of Theorem 13.3 (pp. 279, 280)

Multiply the $`n`$th finite holding time by $`c(Y_{n-1})`$. Use the independent auxiliary exponential whenever the $`n`$th jump time is infinite.

### Proof of Theorem 13.6, (ii) $`\Rightarrow`$ (iii) (p. 282)

In the proof of Theorem 13.6, the shifted process must omit the point at $`\tau_1`$, that is, use the increments after $`\tau_1`$.

### Proof of Proposition 13.7, (ii) $`\Rightarrow`$ (i) (p. 282)

Choose a strictly positive finite upper bound for the departure rates, including when every rate vanishes.

### Proof of Proposition 13.7, (i) $`\Rightarrow`$ (ii) (p. 282)

In the forward implication of Proposition 13.7, cite Theorem 15.3. When the departure probability is zero, the holding time is infinite almost surely.

### Proof of Theorem 13.18 (i)–(ii) (p. 292)

In (i), deduce $`n\{1-f_n(0)\}\to c^{-1}`$ at $`s=0`$. In (ii), replace the subtracted fraction by $`\frac{n\{1-f_n(s_n)\}}{n\{1-f_n(0)\}}`$. The limiting exponential distribution has mean $`c=\sigma^2/2`$.

### Outline of the proof of Theorem 13.20 (p. 293)

The scaled generation jumps need not be $`O(1/n)`$, as critical binary offspring already give first increments of order $`1/\sqrt n`$. Establish continuity of the limit separately and identify its martingale characteristics from the transition kernels.

### Proof of Proposition 14.2 (p. 299)

The characteristic-function argument gives $`c\ge0`$. Treat the identically zero vector separately before standardizing.

### Proof of Lemma 14.23 (p. 314)

In equation (12) multiply $`f`$ pointwise by the sum of the indicators of the distinct dyadic cells.

### Proof of Theorem 14.25 (p. 315)

In (15), replace $`h_k`$ by $`h_m`$. In the induction, treat $`k=1`$ directly by Lemma 14.24, since the contraction with $`h`$ vanishes, and use the displayed calculation for $`k\ge2`$.

**Correction.** The factorization (15) holds for $`h_1,\dots,h_m`$ orthogonal (proved in Lean: [`Kallenberg.multipleWienerItoIntegral_blockTensor_factor`](../Kallenberg/WienerChaos/ChaosExpansion.lean)).

### Proof of Corollary 14.28 (p. 318)

Proof of Corollary 14.28: products of indicators of disjoint sets are not total when $`\mu`$ has atoms. Use instead an orthonormal basis of $`L^2`$ adapted to $`L^2(A)`$ and $`L^2(A^c)`$, the factorization of Hermite polynomials, and the $`L^2`$ contraction of the conditional expectation. The statement is unchanged.

### Proof of Corollary 14.29, necessity (p. 318)

In the necessity proof of Corollary 14.29, apply the sectionwise chaos argument for Lebesgue-almost every time, using Fubini. Multiply the jointly measurable kernels by the support indicators to impose the support condition everywhere.

### Proof of Theorem 15.4, (ii) $`\Rightarrow`$ (i) (p. 327)

Separate the empty process and begin the exhaustion with a restriction having positive probability of a nonzero count. Only then are the normalized location laws uniquely determined.

### Proof of Theorem 15.5 (i) (p. 328)

Allow zero-mass partition pieces with empty Poisson processes and write $`M_S`$ for the intensity space. Both Poisson Laplace-transform references should cite Lemma 15.2 (ii).

### Proof of Theorem 15.5 (ii) (p. 329)

Recover joint count probabilities by evaluating the mixed generating-function derivatives at zero and dividing by the product of the corresponding factorials.

### Proof of Lemma 15.6 (i) and statement and proof of Lemma 15.6 (ii) (p. 329)

For necessity in (i), condition on a count $`n\ge2`$ and use location law $`\mu/\|\mu\|`$. For extended-valued $`f`$, replace (ii) by $`\{\xi f \lt \infty\}=\{\eta(f\wedge1) \lt \infty\}\cap\{\xi\{f=\infty\}=0\}`$ almost surely. Apply the finiteness argument separately on $`\{f \lt \infty\}`$.

### Proof of Theorem 15.8 (ii)–(iii) (p. 331)

Retain $`U`$ in the exponent $`-c\xi U`$ of the thinning calculation. In the diffuse case of (iii) assume that $`\xi`$ is diffuse.

### Proof of Corollary 15.11 (p. 333)

The marked atomic measure is extended Poisson and may have non-Poisson fixed atoms. Use the product of the independent fixed-site Laplace transforms and apply the ordinary Poisson formula only to the remaining component.

### Proof of Corollary 15.11 (p. 333)

Replace the reference to Lemma 15.2 (i) by Lemma 15.2 (ii) and apply its formula only away from the fixed sites. For necessity compare $`1-e^{-x}`$ with $`x\wedge1`$. Treat the fixed sites separately by the convergence criterion for independent nonnegative series.

### Proof of Theorem 15.17 (p. 337)

Give the product martingale a separate symbol and use its zero terminal expectation for positive indices. Apply Theorem 15.8 (i) to the resulting void probabilities.

### Proof of Theorem 15.18 (p. 338)

Reveal the independent marks at the original arrival times. Replace the distribution-function identity by the direct pushforward calculation on the randomized survival intervals.

### Proof of Corollary 15.19 (pp. 338, 339)

Extend bounded rows by independent Poisson tails before applying the time-change theorem. Establish compact-uniform clock approximation in probability and compare compactly supported test integrals.

### Proof of Proposition 15.20 (iii) (p. 339)

In the proof of Proposition 15.20 (iii), replace the direct use of $`E(\xi f-\mu f)^2=\mu f^2`$ by applying the variance identity to differences of elementary approximations $`g_n`$ of $`g`$. This gives $`L^2`$ convergence of $`(\xi-\mu)g_n`$. Direct application to $`g`$ may involve infinite $`\xi g`$ and $`\mu g`$ even when $`\mu g^2 \lt \infty=\mu |g|`$.

### Proof of necessity of condition (iii) in Theorem 15.21 (pp. 340, 342)

In the necessity proof of Theorem 15.21 (iii), apply Lemma 15.23 to finite-measure truncations of the restricted integrand. If their means diverge, pass through finite thresholds to obtain positive probability that the integral is infinite.

### Proof of Lemma 15.24 (p. 341)

Use the predictable indicator of the stochastic interval including its stopping endpoint, so that compensation includes the crossing jump.

### Theorem 15.21 (p. 342)

In the proof of Theorem 15.21, take $`B \subset \{f_1 \gt 1\}`$ with $`0 \lt \mu B \lt \infty`$ in the use of Chebyshev's inequality, and pass to the limit along increasing sets of finite measure.

### Proof of Proposition 16.4, (i) $`\Rightarrow`$ (ii) and (ii) $`\Rightarrow`$ (iii) (p. 348)

Use the expected squared norm of the centered Poisson integral and include the upper radius in the difference annulus. Apply the scalar Fourier estimate coordinatewise. In the proof of Proposition 16.4, (i) $`\Rightarrow`$ (ii), replace $`u\le a`$ by $`0\le u\le a`$ (or $`|u|\le a`$).

### Proof of Proposition 16.4, and remark after Corollary 16.10 (pp. 348, 349, 353)

In the proof of Proposition 16.4 cite Corollary 11.13 (not Lemma 11.13) and use Corollary 7.6 (i) for the characteristic exponent, or extend Lemma 15.2 to imaginary arguments. In the remark after Corollary 16.10, read Theorem 11.5 for Proposition 11.5.

### Proof of Proposition 16.5, (ii) $`\Rightarrow`$ (iii), proof of Proposition 16.6, (i) $`\Rightarrow`$ (ii), and proof of Lemma 16.7 (pp. 349, 350)

In Proposition 16.6 subtract the initial value before normalization and restore it afterward. Use the sequence $`x_n`$ throughout Lemma 16.7 and hypothesis (ii) in the final implication of Proposition 16.5.

### Proof of Lemma 16.8 (p. 351)

Index the partition cells using $`s/h`$. Remove each fixed jump by subtracting its step process beginning at the jump time.

### Proof of Proposition 16.9 (p. 352)

Split $`m_n`$ into $`k_n=\max(1,\lceil n\lVert m_n\rVert\rceil)`$ equal deterministic summands, which also handles the zero vector.

### Proof of Corollary 16.10 (iii) (p. 353)

Integrate against the expected jump measure and index both terms of the final sum by the summation variable $`s`$.

### Proof of Corollary 16.11 (p. 354)

For canonical truncation $`h(x)=x1_{\{\lvert x\rvert\le1\}}`$, the drift of $`rX`$ is $`rb+\int(h(rx)-rh(x))\nu(dx)`$. The additional deterministic drift is absorbed by the centering allowed in weak stability.

### Proof of Theorem 16.12 and definition of an extended subordinator immediately preceding Lemma 16.13 (pp. 355, 356)

Use $`T_r`$ consistently in the stopped exponential argument. Allow zero killing rate and infinite lifetime in the definition of extended subordinators.

**Checked in Lean:** [`Kallenberg.condExp_indicator_sub_eq_iff_exists_isExtendedSubordinator`](../Kallenberg/LevyProcesses/StableProcesses.lean).

### Proof of Theorem 16.14 (p. 357)

In the proof of Theorem 16.14, use $`J^h`$ as the target large-jump component in the coupling estimate. The small-error cutoff follows by diagonalization over continuity radii tending to zero.

### Proof of Theorem 16.18 (p. 358)

Define both normalized discrete statistics to be zero when the Poisson count $`N_n`$ vanishes.

### Proof of Lemma 16.21 (ii) (p. 360)

Conditional independence given the clock holds for the future increments $`\theta_s\tilde M-\tilde M_s`$. Their conditional first and second moments give the martingale and bracket identities.

### Proof of Lemma 16.23 (ii) (pp. 362, 363)

Use the common jump cutoff $`2cx`$ in both cases, which bounds the stopped modulus by $`3cx`$. Restore the expectation in the square bound and the truncated maximum in the final probability decomposition.

### Proof of Theorem 16.22 (pp. 363, 364)

In Theorem 16.22, define the auxiliary stopping time using the càdlàg conditional-probability martingale of the event $`Y^* \gt cx/2`$. Apply the absorption argument to bounded truncations of the growth function before passing to the limit.

### Proof of Theorem 16.22 (p. 364)

In the proof of Theorem 16.22 first integrate the tail inequality over a bounded interval, absorb the finite truncated expectation, and then use monotone convergence to avoid subtracting infinite expectations.

### Proof of Theorem 17.4 (ii), density of $`\mathcal D`$ (p. 371)

In Theorem 17.4 choose the separating functional nonzero on $`C_0`$ before extending it to the compactification. The limiting argument establishes vanishing on $`C_0`$.

### Proofs of Lemma 17.22 and Theorem 17.23 (ii) (p. 384)

Replace $`t\sum_{n\ge0}P\{\tau_h\ge nt\}=t\sum_{n\ge0}p^n`$ by the corresponding inequality $`\le`$. For maximality, use (15) and the absorbing-point condition to construct a common extension on the sum of the two domains before applying Lemma 17.12.

### Paragraph immediately preceding Lemma 18.1 and proof of Lemma 18.1, both directions (p. 396)

Apply bounded-martingale localization to $`M-M_0`$. In both directions of the proof, subtract $`M_0`$ from the stopped processes asserted to be true martingales whenever $`M_0`$ need not be integrable.

### Proof of Proposition 18.6 (p. 400)

In the converse proof of Proposition 18.6, stop each martingale when its bracket reaches a fixed positive level before invoking square-integrability and the maximal inequality. Convergence of the terminal brackets in probability alone gives no square-integrability bound.

### Proof of Theorem 18.24 (i)–(ii) (p. 412)

In Theorem 18.24, establish constancy of both canonical components across skipped intervals and transfer localizers through the inverse clock before optional sampling. Subtract $`X_0`$ from the stopped process in the indicator-integral calculation.

### Proof of Proposition 18.26, integrability criterion preceding (18) (p. 414)

In Proposition 18.26, specify the integrability criterion separately for each coordinate, requiring local integrability of $`(f^i)^2a^{ii}`$ and $`\lvert f^ib^i\rvert`$ without summation over $`i`$.

### Proof of Theorem 19.4, immediately after (2) (p. 420)

Theorem 18.24 requires finite time changes. In Theorem 19.4, first close the martingales stopped at bounded bracket levels in $`L^2`$ and apply optional sampling at the possibly infinite inverse times.

### Proof of Corollary 19.7 (p. 423)

Apply Theorem 19.5 (ii) with $`f(z)=\log z`$ to $`B`$, and call $`M`$ an isotropic local martingale. Show that the inverse clock is $`\int_0^s e^{2X_r}\,dr`$, so the radius is determined by $`X`$ and is independent of $`Y`$.

### Proof of Theorem 19.13 (pp. 427, 428)

In Theorem 19.13 construct the pseudoinverse integral by bounded truncations in the joint covariance norm, since the individual scalar integrals may fail to exist. Replace the auxiliary driver $`Y`$ in the final display by $`X`$.

### Proof of Proposition 19.14, paragraph preceding the conditional transform (p. 429)

In the proof of Proposition 19.14, $`Z_\infty`$ need not be integrable, so $`E(Z_\infty; A) = PA`$ on events $`A \in \mathcal F_0`$ where $`\rho_{t_h,t_k}`$ and $`\mu B_k`$ are bounded does not extend to all $`A \in \mathcal F_0`$. Instead, multiply on those bounded events by the bounded $`\mathcal F_0`$-measurable inverse normalization to identify the conditional expectation of $`\exp(i \sum_k c_k X_{t_k} - \sum_k u_k \eta B_k)`$, and then exhaust $`\Omega`$.

### Proof of Theorem 19.16 (pp. 430, 431)

In Theorem 19.16 maintain joint parameter-progressivity throughout the induction and set the integrand to zero on exceptional parameter sections before applying the parameterized integration theorem. Joint progressivity then passes to the diagonal substitution.

### Proof of Theorem 20.2 (iv) (p. 442)

In Theorem 20.2 (iv), first approximate bounded integrands using the enlarged jump clock. Extend the jump formula to general integrands by truncation and almost surely locally uniform subsequential convergence of the integrals.

### Proof of Theorem 20.4, construction and uniqueness argument (pp. 443, 444)

In Theorem 20.4, apply bounded-jump square-integrability localization to $`M`$ minus its initial value. Use the total variation measure of $`A`$ in the simultaneous approximation.

### Proof of Theorem 20.6 (viii) (p. 445)

In the proof of Theorem 20.6 (viii) impose $`\lvert\Delta A\rvert\le\varepsilon`$ when estimating the remaining small jumps.

### Proof of Theorem 20.9 (p. 449)

Apply Lemma 20.10 to $`Z-Z_0`$ in the proof of Theorem 20.9. The initial-value terms cancel because $`A_0=0`$.

### Proof of Theorem 20.14 (i) (pp. 453, 454)

Replace the compensator estimate by $`\tfrac12 E\hat A_\infty^2\le E\int\hat A\,d\hat A=E\int\hat A\,dA=E(\hat A_\tau\mathbf1_{\{\tau \lt \infty\}})\le E\hat A_\tau=EA_\tau\le1`$. For continuity of $`[M,N]`$, replace the reference to (14) by Theorem 20.6 (iv).

### Proof of Lemma 20.19 (p. 457)

In the proof of Lemma 20.19, use $`e^y\ge 1+y`$ for $`y\ge 0`$, equivalently $`e^{-y}\le 1/(1+y)`$.

### Proof of Corollary 20.21, (i) $`\Rightarrow`$ (ii) (p. 459)

The quasi-martingale assertion is unjustified and fails globally for the deterministic semimartingale $`X_t=t`$. Prove finite variation directly using normalized signed partition increments and continuity of stochastic integration.

### Proof of Lemma 20.23, separation argument leading to (18) (p. 460)

Replace the convex tight family by its convex hull with zero before separation. This ensures that the supremum in (18) is nonnegative and gives the required strict positivity.

### Sufficiency proof of Theorem 20.22, paragraph preceding (19) (p. 461)

In Theorem 20.22, apply the maximal bound separately on each finite horizon. A uniform upper bound on the expectations of the elementary gains suffices for (19).

### Proof of Lemma 20.24, final two displays (p. 461)

An open-level exit can attain the boundary exactly. Use exits above 2n and bound their stopped values against the threshold n.

### Lemma 21.5 (pp. 468, 469)

In the proof of Lemma 21.5, compact convergence of $`f_n`$ and $`\partial_i f_n`$ neither implies uniform linear growth nor controls $`\partial_i f_n(\xi^{(n)}) D\xi_i^{(n)}`$ in $`L^p`$. Choose mollifications $`f_n`$ with uniformly bounded first derivatives, use the uniform Lipschitz bound for $`f_n(\xi^{(n)}) \to f(\xi)`$ in $`L^p`$, and pass to an a.s.-convergent subsequence of $`\xi^{(n)}`$ to obtain $`\partial_i f_n(\xi^{(n)}) D\xi_i^{(n)} \to \partial_i f(\xi) D\xi_i`$ in $`L^p(\zeta, H)`$.

### Paragraph preceding Lemma 21.6, proof of (ii) $`\Rightarrow`$ (i), and Hilbert-valued extension following Lemma 21.6 (p. 469)

Identify the derivative graph with a closed subspace of the product and justify membership in $`D_{1,p}`$ before applying weak compactness in Lemma 21.6. For Hilbert-valued extensions use Bochner $`L^p`$ spaces with Hilbert-space norms inside the probability integral.

### Proof of Lemma 21.14, (i) $`\Rightarrow`$ (ii) (p. 472)

Replace $`c^2=E\lvert D^*Y\rvert^2`$ by “any $`c \gt 0`$ satisfying $`c\ge E\lvert D^*Y\rvert^2`$.”

### Proof of Lemma 21.18 and statement and proof of Corollary 21.19 (p. 475)

Require finite measure of A in Corollary 21.19 and approximate within the complementary Gaussian subspace. In Lemma 21.18 first establish duality against bounded smooth cylinder tests with bounded derivatives.

### Proof of Theorem 21.20 (p. 476)

In Theorem 21.20 use hypothesis (ii) and the symmetrization identity to establish derivative summability before differentiating the divergence series. Correct the operator to $`D^*X`$ and the derivative multipliers to $`n+1`$ and $`n`$ respectively.

### Proof of Theorem 21.29 (p. 483)

Apply commutation to the integrand stopped at $`t`$ and integrate the sectionwise isometry over the parameters. Replace $`(X\cdot B)_1`$ by $`(X\cdot B)_t`$ in the assertion for all $`t`$, and $`(X\cdot)_t`$ by $`(X\cdot B)_t`$ in the projection argument.

### Proof of Theorem 21.30 (ii) (p. 484)

In Theorem 21.30 (ii), replace the initial moment-difference estimate by the additive bound $`E|\xi|^p\le 2^{p-1}(|E\xi|^p+E|\xi-E\xi|^p)`$, then apply the martingale and Jensen inequalities.

### Proof of Lemma 22.4 (p. 491)

When the common first moment $`c`$ vanishes, the centered distribution is concentrated at zero. Choose the mixing distribution concentrated at $`(0,0)`$ separately.

### Opening of the proof of Theorem 22.11 (p. 496)

The occupation and last-opposite-sign functionals on the step interpolation differ from their discrete counterparts by at most 1/n. Only the first-maximum identity is exact in general.

### Proof of Theorem 22.13 (i) (pp. 496, 497)

In Theorem 22.13 (i), use the strong law to bound the time discrepancy by $`\varepsilon n`$ uniformly up to time $`n`$ with high probability. Apply Brownian scaling to $`w(B,2n,\varepsilon n)`$ and then let $`\varepsilon\downarrow0`$.

### Proof of Theorem 22.13 (ii) and (i) (p. 497)

The renewal-time identities omit the initial delay in the first display and can miscount coincident renewals throughout. Use the last renewal index at or before each observation time and control the remaining waiting-time gap.

### Proof of Lemma 22.18 (pp. 500, 501)

In Lemma 22.18, cite Theorem 9.17. Apply monotone convergence to the finite-horizon maximal inequalities before taking the limit in n.

### Proof of Theorem 22.17 (i) (p. 501)

In the modulus estimate for Theorem 22.17 (i), define the mesh as the sum of the supremum of the absolute clock errors and the supremum of the squared increments. The interval following quadratic time $`k`$ has length given by squared increment $`k+1`$.

### Proof of Theorem 22.17 (ii) (p. 502)

In the predictable-clock portion of the proof of Theorem 22.17, define $`\kappa_n`$ as the first $`k`$ for which $`[M^n]_k`$ exceeds 2.

### Proof of Theorem 22.20 (p. 502)

In Theorem 22.20, stop each centered coordinate walk at the end of the fixed time interval before applying Theorem 22.17 (ii). Rescale by a sufficiently large constant to bound both jumps and terminal predictable quadratic variation by one.

### Proof of Theorem 23.6 (p. 511)

Denote the unscaled partial sums by $`S_k`$ and use their running maximum in the maximal estimate. The normalized interpolants converge in finite-dimensional distributions to $`B`$.

### Converse proof of Lemma 23.10 (ii) (pp. 513, 514)

In the converse proof of Lemma 23.10 (ii), part (i) cannot be applied before establishing that $`x`$ is continuous, because part (i) requires the dense set $`T`$ to consist of continuity points of $`x`$. Instead, pass to the limit on pairs of points in $`T`$ using $`\lim_{h \to 0} \limsup_{n \to \infty} w_t(x_n, h) = 0`$ and extend to $`\mathsf{R}_+`$ by right-continuity of $`x`$ to obtain the continuity of $`x`$ first.

### Proof of Lemma 23.10 (ii), display (12) (p. 514)

In the proof of Lemma 23.10 (ii), display (12), replace the upper bound by $`2\tilde w_t(x,h) + 2J_t(x)`$. The last interval of a partition may be shorter than $`h`$, so two jumps can be within distance $`h`$ when the second occurs at $`t`$; for example $`t = 1`$, $`h = 1/2`$ and unit jumps at $`0.9`$ and $`1`$. The lemma itself is not affected.

**Checked in Lean:** [`Kallenberg.exists_two_mul_modifiedModulus_add_lt_modulusOfContinuityOn`](../Kallenberg/FunctionalConvergence/PathCompactness.lean), [`Kallenberg.modifiedModulus_sup_le_modulusOfContinuityOn_le`](../Kallenberg/FunctionalConvergence/PathCompactness.lean).

### Proof of Theorem 23.14 (p. 516)

After a non-grid stopping time, the number of future increments can be either $`\lfloor m_nh_n\rfloor`$ or one more. Apply the strong Markov property and bound both possibilities.

### Proof of Theorem 23.16, implication (ii) $`\Rightarrow`$ (i) (pp. 518, 519)

In the proof of Theorem 23.16, when convergence is assumed only for simple functions over the dissecting semi-ring $`\mathcal{I}`$, $`E\xi_n \overset{v}{\to} E\xi`$ does not follow from the definition of vague convergence, and must instead be deduced via the Portmanteau theorem by approximating open sets from below by finite disjoint unions in $`\mathcal{I}`$. In the next paragraph, Lemma 23.17 cannot be applied to $`\mathcal{I}_+`$ for the subsequential limit $`\eta`$ until Lemma 23.18 (applied to the ring generated by $`\mathcal{I}`$) has shown $`\mathcal{I} \subset \hat{\mathcal{S}}_\eta`$.

### Equation (21) in the proof of Theorem 23.20 (p. 521)

Replace the inner liminf in (21) by limsup. The preceding estimate proves this stronger bound, which supplies the required tightness criterion.

### Proof of Lemma 24.1 (ii) (pp. 530, 531)

The midpoint inequality in Lemma 24.1 (ii) holds for all real $`x`$ and $`y`$. Dyadic iteration and monotonicity give full convexity.

### Proof of Theorem 24.3 (p. 533)

At $`x=m`$, replace $`n^{-1}P\{\bar\xi_n\ge y\}`$ by $`n^{-1}\log P\{\bar\xi_n\ge y\}`$. In the truncation argument, replace the assertion that $`\Lambda'`$ is unbounded by a uniform bound on the maximizing nonnegative parameters for $`m\le x \lt b`$, using a positive tail probability above $`x`$. The endpoint $`x=b \lt \infty`$ was treated separately.

### Proof of Corollary 24.4 (i) (pp. 533, 534)

In the proof of Corollary 24.4, $`m = E\xi = -\infty`$ is permitted, in which case the difference quotients $`(e^{u\xi} - 1)/u`$ converge as $`u \downarrow 0`$ to a nonintegrable variable and dominated convergence does not apply. Split into $`\{\xi \ge 0\}`$ and $`\{\xi \lt 0\}`$, applying dominated convergence to the positive part (and to $`E e^{u\xi} \to 1`$) and monotone convergence to the negative part to obtain $`\Lambda'(0+) = m`$.

### Gaussian regularization in the lower-bound proof of Theorem 24.5 (p. 535)

Replace the displayed lower bound for $`\Lambda_{\xi+\sigma\zeta}(u)/\lvert u\rvert`$ by $`\sigma^2\lvert u\rvert/2-\lvert E\xi\rvert`$, by Jensen’s inequality. This still tends to infinity as $`\lvert u\rvert\to\infty`$.

### Upper-bound proof of Theorem 24.12 (p. 545)

In the upper-bound proof of Theorem 24.12, take the probability of membership in the closure of the finite-dimensional projection. The projection itself need not be measurable. In the upper-bound part of the proof of Theorem 24.12, read "$`A\subset S^\infty`$" for "$`A\subset S`$".

### Proof of Lemma 24.16 (ii) (p. 549)

In the finite-partition proof of Lemma 24.16 (ii), take $`x\in\mathbb R^n`$ and replace the final $`\log p_k`$ in the supremum display by $`\log p_n`$. Omit cells with $`\mu_k=0`$ before forming $`p_k=\nu_k/\mu_k`$. Carry the preceding limiting interpretation for $`p_k=0`$ into the supremum display.

### Proof of Corollary 25.13 (p. 566)

In Corollary 25.13 obtain a common invariant representative from the limsup of bounded diagonal rectangular averages and then use truncation. Separate almost-sure measurability for each invariant $`\sigma`$-field does not by itself justify measurability for their intersection.

### Proof of Theorem 25.21, matrix sandwich inequality (p. 573)

In the proof of Theorem 25.21, restrict the matrix sandwich inequality to $`n \ge 2`$ (taking the empty product $`X^3 \cdots X^2`$ at $`n = 2`$ as the identity matrix, or to $`n \ge 3`$), since the lower bound fails for $`n = 1`$.

### Proof of Lemma 26.3 (ii) (p. 589)

In Lemma 26.3 (ii), the function $`f_r-r`$ may fail to be integrable on an infinite measure space. Apply the finite-horizon maximal argument to the positive part of the maximum of $`S_kf_r-kr`$ before passing to the limit.

### Proof of Lemma 26.5 (p. 591)

In Lemma 26.5 the initial bound is $`\mu((f-\varepsilon g)^+)\le\mu f`$. Apply the positive-support argument to $`T^jf`$ and $`T^jg`$ for every $`j\ge 0`$ and take the union of the resulting supports.

### Proof of Lemma 26.13 (p. 601)

In Lemma 26.13 the final difference of potentials can be undefined when both are infinite. Add the preceding nonnegative integral to the smaller potential to establish the resolvent identity without subtraction.

### Proof of Theorem 26.20 (ii), null-recurrent case, and proof of Theorem 26.21 (ii) (pp. 607, 608)

In the null-recurrent case of Theorem 26.20 choose the infinite locally finite invariant measure furnished by Theorem 26.18. In Theorem 26.21 (ii) apply the discrete operator theorem to the unit-time occupation integral and interpolate.

### Proof of Theorem 27.7, first completion recursion and equation (7) (p. 618)

In Theorem 27.7 restrict the first completion recursion to $`m\le j \lt n`$ and equation (7) to $`n\le k \lt m`$, avoiding minima of empty sets.

### Proof of Theorem 27.14 (p. 624)

In Theorem 27.14 an endpoint-fixing Skorohod time change cannot align the final grid jump with an interior sampled jump. Establish squared-jump tightness first and replace the almost-sure approximation by convergence in probability.

### Proof of Corollary 28.7 (ii) (p. 638)

In Corollary 28.7 (ii) extend to rational subsets of all arities up to $`d`$ and omit coordinates with zero index in the embedding. The sufficiency display must remove the individual input and output at $`J`$ and restrict the output array to arities at most $`\#J`$.

### Proof of Theorem 28.17, converse implications in (iv)–(vi) (pp. 650, 651)

In Theorem 28.17 (iv)–(vi), averaging the coding function does not follow from equality of conditional and unconditional laws. Use conditional product distributions in (iv)–(v) and a separate argument establishing zero conditional uncertainty in (vi).

### Proofs of Lemmas 28.20 and 28.22 (pp. 653, 655)

In Lemma 28.20 bound the conditional moment by $`n^{\max(p-1,0)}\sum_{k=1}^n E^{X^-}\lvert\xi_{-k}\rvert^{2p}`$, since conditioning destroys symmetry between negative columns. In Lemma 28.22 the common conditional Gaussian variance is $`\sigma^2`$, which need not equal one.

### Proof of Lemma 28.21 (pp. 653, 654)

In Lemma 28.21, index the singular-value decomposition and density argument by the possibly finite or empty set of positive singular values. Complete the Gaussian arrays with independent auxiliary coordinates having zero coefficients and obtain almost sure series convergence after establishing Gaussian independence.

### Beginning of the proof of Theorem 29.11, through (5) (p. 670)

Write $`m=E\gamma \gt 0`$, take $`\nu=\nu_0/m`$, and use $`c=1`$ for the occupation-clock drift when $`L=1_\Xi\cdot\lambda`$. Retain the definition of $`\tilde\kappa`$ before (4). Before (5) define $`\tilde\kappa_h=\inf\{j:l(\tilde Y_j^h)=\infty\}`$, and replace (5) by $`(Y_j^h:j\le\kappa_h)\overset d=(\tilde Y_j^h:j\le\tilde\kappa_h)`$, $`h\in(0,\hat h)`$.

### Final display and following sentence in the proof of Theorem 29.13 (p. 672)

At the end of Theorem 29.13 the pushforward of Lebesgue measure by the inverse clock, restricted to finite times, is the local-time measure $`\zeta`$.

### Proof of Theorem 29.17, display defining $`M_t`$ (p. 675)

In the proof of Theorem 29.17, restrict the time parameter of the displayed martingale $`M_t`$ from $`t \in [0, a)`$ to $`t \in [0, a) \cap [0, 1]`$, since the preceding excursion formula holds only for levels $`1 - t \in [0, 1]`$ and $`M_t`$ fails to be a martingale past $`t = 1`$ when $`a \gt 1`$.

### Proof of Lemma 29.20, first chain of integral equalities following the definition of $`g`$ (pp. 676, 677)

In the proof of Lemma 29.20, substituting $`A_s \circ \theta_t = A_{s+t} - A_t`$ under the integral against $`dA_t`$ is not immediate from (11), whose exceptional null set may depend on $`t`$ while $`dA_t`$ can be singular. One must first replace $`A`$ by an indistinguishable perfect version, or establish additivity at finite stopping times and apply it at the inverse levels of $`A`$.

### First paragraph of the proof of Theorem 29.21 (p. 678)

At the beginning of Theorem 29.21 use monotone convergence when removing the finite Revuz weights, since the limiting potentials may be infinite.

### Proof of Theorem 30.1 and proof of Lemma 30.4 (pp. 687, 688)

In Theorem 30.1 compute the characteristic measure from the Poisson processes of nonzero marks. In Lemma 30.4 use $`\lambda_{nj}`$ in the individual Poisson tail exponent and $`\lambda_n`$ in the final row bound.

### Proof of Theorem 30.5 (i), forward implication after the first Laplace-functional display (p. 689)

In the proof of Theorem 30.5 (i), restrict the test function $`f`$ to $`\hat{C}_S`$ rather than arbitrary measurable $`f \in \mathcal{S}_+`$ with bounded support, so that $`g = 1 - e^{-f}`$ belongs to $`\hat{C}_S`$ and vague convergence in distribution $`\eta_n \nu_n \overset{vd}{\longrightarrow} \eta`$ implies $`E e^{-\xi_n f} \to E e^{-\eta g}`$.

### Proofs of Lemma 30.6 (i), Theorem 30.5 (ii), and Corollary 30.8 (pp. 689, 690)

In Lemma 30.6 apply the Laplace estimates also to bounded sets outside compact subsets, and in Theorem 30.5 (ii) conclude convergence first for $`\zeta_n`$. In Corollary 30.8 identify each thinning parent by uniqueness of the joint count generating functions.

### Opening paragraph of the proof of Theorem 30.12 (i) (p. 693)

In the proof of Theorem 30.12 (i), a single smoothing width $`h \gt 0`$ cannot yield a measure-determining sequence $`f_k=\lambda_h\ast g_k`$, because on $`\mathbb{R}^d`$ the measure $`(1+\cos(2\pi x_1/h))\lambda^d(dx)`$ integrates every $`\lambda_h\ast g`$ to the same value as $`\lambda^d`$. Allow the width to vary with $`k`$, setting $`f_k=\lambda_{h_k}\ast g_k`$ with $`h_k\downarrow 0`$.

### Theorem 30.14 (pp. 694, 695, 696)

In the proof of Theorem 30.14 (i), the uniform bound on the first partial derivatives of $`\varphi^{\ast n}`$ is $`|\partial_i\varphi^{\ast n}|\lesssim n^{-(d+1)/2}`$ (attained at $`y=\pm\sqrt{n}\,e_i`$), not $`n^{-1-d/2}`$. The corrected bound still gives $`n^{d/2}\|\varphi^{\ast n}\ast\delta_x-\varphi^{\ast n}\|_\infty\to 0`$ and hence the stated limit.

### Proof of Corollary 30.15 (pp. 694, 696)

In the proof of Corollary 30.15, the sentence 'Now (i) and (ii) follow by Theorem 30.13' should read 'Now (iii) and (iv) follow by Corollary 30.13'. For tightness, condition on the sample intensity and truncate it before applying the first-moment bound.

### Proof of Theorem 30.17, paragraph deriving separate translation invariance of $`\mu_{p,q}`$ (p. 697)

In Theorem 30.17 the decomposition into vectors of the two spanning subspaces need not be unique. Use surjectivity of the simultaneous orthogonal-projection map onto the two offset spaces.

### Proof of Lemma 30.19, from (3) through the argument following (6) (pp. 698, 699, 700)

Choose the auxiliary orthonormal directions in $`u`$ on a family of flats of full $`\lambda_k`$-measure. Only $`p`$ is independent of $`(y,s)`$. Generate $`s`$ as a uniform $`(k-1)`$-plane in $`x_1^\perp`$. In the $`L^2`$ approximation following (4), use $`\int_C\lvert(f-f_n)\circ g_\varepsilon\rvert^2\,d\mu\le\int\lvert f-f_n\rvert^2\,d\mu`$ and restrict the convergence argument to $`C`$.

### Theorem 30.18 (p. 700)

In the proof of Theorem 30.18, a vector of $`\varphi`$ outside the $`\varphi`$-projection of $`u`$ need not be orthogonal to $`u`$. If the projection is not all of $`\varphi`$, take instead a nonzero $`y \in \varphi`$ orthogonal to the projection; then $`y \in u^\perp \cap \varphi = \{0\}`$, a contradiction.

### Partial proof of Theorem 30.20, implication $`(L_r\ne0)\Rightarrow\mathrm{(iii)}`$ (pp. 703, 704)

In Theorem 30.20 compare the Cesàro law after application of the cluster kernel with the original Cesàro law and justify passage to the limit by compact Laplace cutoffs and the uniform intensity bound. Obtain arbitrary positive intensity by independent Poisson superposition of invariant copies.

### Partial proof of Lemma 30.23 (ii) and concluding proof of Theorem 30.20, (iii) $`\Rightarrow`$ (i) (pp. 704, 705)

Bound the retained mass of an arbitrary radius-$`r`$ ball by a dimension-dependent multiple of $`k`$. Enlarge the hitting radius in the smoothing argument while keeping the truncated cluster fixed.

### Proof of Lemma 30.24, case $`d=0`$, and paragraph introducing the increasing Palm trees immediately before Theorem 30.25 (p. 706)

The reduced size-biased generating function is $`E[s^{\eta_i-1}]=f_i'(s)`$. In the increasing Palm construction, fresh immigration is conditionally independent of the preceding tree given the preceding spine location.

### Proof of Theorem 31.18, (ii) $`\Rightarrow`$ (i) (p. 729)

Common translation invariance does not imply binomiality. Establish separate uniformity of the time coordinates using the deletion identity, then derive the Cox representation by thinning and identify its directing measure.

### Proof of Corollary 31.20 (p. 730)

Use the full compound Campbell measure restricted to deletions supported inside $`B`$ and residual configurations void in $`B`$. Disintegration and normalization give the conditional law of the outside configuration.

### Opening of the proof of Theorem 32.10, proof of Theorem 32.10 (i), and proof of Theorem 32.11 (i) at (17) (pp. 744, 745)

In Theorem 32.10 define the path-law space with time index $`\mathbb R_+`$. For the countability argument use a countable generating class of past cylinder events.

### Proof of Proposition 32.13 (p. 746)

To obtain generator $`c^2A`$ under the inverse time change, integrate $`c^{-2}`$ along the original process when defining the clock. The displayed clock instead gives generator $`c^{-2}A`$.

### Proof of Theorem 33.1 (i), converse direction, equation (8) (p. 754)

In equation (8) the indicator should test whether the diffusion coefficient is nonzero, unless nonnegativity has already been imposed.

### Statements and proofs of Lemma 33.4 and Theorems 33.5 and 33.6 (pp. 755, 756)

Use the same Brownian driver throughout 33.4–33.6, cite (9) at the end of 33.4 and use $`s`$ throughout the stochastic integral in 33.5. Localize the comparisons and bound the intermediate solution between the two given solutions to exclude explosion.

### Proof of Theorem 33.9 (pp. 761, 762)

Proof of Theorem 33.9, general case: define $`\zeta`$ and its analogue for the time-changed process as the first exit times from the interior, $`\zeta = \inf\{t; X_t \notin I^o\}`$, instead of the last times in it. In the absorbing case, in the last of the three displayed equalities, read $`dx`$ for $`dt`$; and $`A`$ is strictly increasing only up to the time when the Brownian motion leaves $`I^o`$, which differs from the exit time $`\zeta`$ of $`X`$. The statement is not affected by these points.

### Proof of Theorem 34.1 (i) (p. 773)

In the last display, replace $`E_xu(0,X_t)`$ by $`E_x\{e^{-V_t}u(0,X_t)\}`$. Moreover, $`u(t-s,\cdot)`$ need not belong to $`\mathcal D`$, and $`M`$ is not continuous when $`X`$ can be killed. Multiply $`u(t-s,\cdot)`$ by smooth cutoff functions with compact support, apply Lemma 17.21 up to the exit time from a ball, with a local martingale that may jump at $`\zeta`$, and let the radius tend to infinity.

### Proof of Theorem 34.1 (ii) (p. 773)

Here $`u`$ solves (2) in the sense of the generator, and need not be of class $`C^{1,2}`$. The proof shows that the generator $`\tilde A`$ of $`(\tilde T_t)`$ extends $`A-v`$ on $`\mathcal D`$. To apply Theorem 17.6 one also needs that the domain of $`\tilde A`$ is $`\mathcal D`$, which holds since $`t^{-1}(\tilde T_tf-T_tf)\to-vf`$ in $`C_0`$ for every $`f\in C_0`$.

### Proof of Theorem 34.2 (p. 774)

Theorem 32.11 assumes the uniqueness that is being proved. Use instead the martingale $`u(t+h-s,X_s)`$ on $`[t,t+h]`$, which gives $`E\{f(X_{t+h});X\in C\}=E\{u(h,X_t);X\in C\}`$, and the same for $`Y`$; the right-hand sides agree by the induction hypothesis.

### Proof of Theorem 34.5 (iii) and proof of Theorem 34.7 (i) (pp. 777, 778)

In the uniqueness proof of 34.5 exempt constant harmonic functions from the assertion about local extrema. In 34.7 use equicontinuity locally in the interior variable.

### Proof of Lemma 34.9, planar estimate and concluding one-dimensional case (p. 779)

The radius and initial point in the planar estimate of Lemma 34.9 are inconsistent. For bounded domains use the uniform geometric exit tail and the killed semigroup to bound the transition density exponentially at large times.

### Proof of Lemma 34.10, planar case (p. 780)

The enlargement in Lemma 34.10 can destroy planar Greenianity. Keep the original domain and bound successive occupation periods using a uniform positive probability of exit within a fixed time from the bounded set.

### Proofs of Theorem 34.12, Lemma 34.13 and Corollary 34.17 (pp. 782, 783, 786)

Before invoking uniqueness in 34.12 and 34.17 establish global finiteness by local integrability and harmonic averaging off the support, applying this also to total variation for signed charges. Integrate the identity in 34.13 in additive form to avoid subtracting infinite diagonal values.

### Proof of Lemma 34.23, construction of the measures $`\nu_j`$ and $`\nu`$ (p. 790)

In Lemma 34.23 restrict the summand measures to nonempty configurations before forming their sum. The hitting identity for the full union then gives total mass one.

### Proof of Lemma 34.30 and conclusion of the proof of Theorem 34.29 (i) (pp. 795, 796)

In Lemma 34.30 restrict the shifted absolute-continuity argument to survival at the shift time and localize the initial value when necessary. The construction establishes almost-sure additivity for each fixed shift.

### Proof of Theorem 34.31 (iv) and hypothesis of Proposition 34.32 (p. 797)

For an arbitrary harmonic minorant $`k\le f`$, apply localization and Fatou's lemma to the nonnegative local martingale $`f(X)-k(X)+A`$ to obtain $`k\le f-U_A=h`$. In Proposition 34.32, add that the hypothesis that $`U(1_D\nu)`$ is bounded for every bounded domain $`D`$ forces $`\nu=0`$ when $`d=1,2`$.

### Proposition 34.32 (iii) (pp. 797, 798, 799, 801, 802)

In the proof of Proposition 34.32 (iii), the hypothesis that $`U(1_D\nu)`$ is bounded on bounded domains $`D`$ does not make $`G^D\nu`$ harmonic (or finite) on $`D\setminus\mathrm{supp}\,\nu`$ for unbounded domains $`D`$: on $`\mathbb{R}^3`$ with $`\nu(dy)=1\{|y| \gt 1\}\,dy`$, the hypothesis holds while $`G^{\mathbb{R}^3}\nu\equiv\infty`$ on the open unit ball $`\mathbb{R}^3\setminus\mathrm{supp}\,\nu`$. Apply the argument to bounded domains $`D_n\uparrow\mathbb{R}^d`$ and pass to the union.

### Theorem 35.22, statement and proof (pp. 821, 822)

In the proof of (i) $`\Rightarrow`$ (ii)–(iii), normal coordinates $`h^i`$ have orthonormal gradients only at $`x`$, so $`[h^i\circ M, h^j\circ M] = \delta^{ij} [h^i\circ M]`$ and $`[h^i\circ M] = [h^1\circ M]`$ do not follow near $`x`$; use instead pairs of functions with orthogonal gradients of equal norm throughout a neighborhood. In the proof of (ii) $`\Rightarrow`$ (i), delete the factor $`\mathrm{tr}\, e^{\otimes 2}`$ in the last displayed line. In the statement and proof, division by $`n`$ requires $`n \ge 1`$.

### Proof of Theorem 35.24, (i) $`\Rightarrow`$ (iii) (p. 823)

In the proof of 35.24 (i) $`\Rightarrow`$ (iii), integrate both the Laplacian and the trace against $`\rho[M]/\dim S`$.

### Proof of Theorem 35.25, (i) $`\Rightarrow`$ (ii), opening paragraph (p. 824)

In the proof of Theorem 35.25, $`(\mathrm{i})\Rightarrow(\mathrm{ii})`$, the map sending $`X|_{[s,t]}`$ to $`b[X]_t-b[X]_s`$ is not left-invariant for an arbitrary bilinear form $`b`$: on $`(\mathbb{R},+)`$ for Brownian motion $`B`$ and $`b(x)=x\,dx\otimes dx`$, $`b[B]_t-b[B]_s=\int_s^t B_r\,dr`$ changes by $`a(t-s)`$ under translation by $`a`$. Restrict to left-invariant bilinear forms $`b`$ (or pull $`b`$ back under left translations).

### Proof of Lemma A5.1 (iii), converse inclusion, final two displays (p. 840)

The intersection over a dense subset of the entire time domain describes a global uniform bound. Use a weighted sum of truncated suprema over a compact exhaustion, computing each supremum on a countable dense subset of its compact.

### Proof of Theorem A6.1 (ii) (p. 844)

Use the compactifying transform $`u\mapsto u/(1+u)`$, with value $`1`$ at infinity, in the distance-difference and equicontinuity arguments. Let $`f`$ denote the extended-valued pointwise limit of the original distances. In the final compact-set argument replace the asserted convergence to $`\rho(s,F)`$ by $`0\le\rho(s,F_n)\le\rho(s,s_n)\to0`$, whence $`f(s)=0`$ and $`s\in F\cap K`$.

### Proof of Lemma A6.2 (p. 845)

In A6.2 use one metric and replace the neighborhood closure equality by $`K_\varepsilon\subseteq\overline{K_\varepsilon}\subseteq K_{\varepsilon+\delta}`$ for every $`\delta \gt 0`$. Monotonicity then gives the desired equality of values at continuity radii.

## Exercises

### Exercise 1.4 (p. 31)

In Exercise 1.4, take the supremum over compact sets $`K\subseteq B`$.

### Exercise 2.6 (p. 54)

In Exercise 2.6 write $`\bigwedge_{i\in I}\mu_i`$ and $`\bigvee_{i\in I}\mu_i`$ for the two lattice bounds.

### Exercises 3.6 and 3.7 (p. 77)

Exercise 3.6 refers to Theorem 3.10 (i) and should retain s-finiteness when generalizing the action. In Exercise 3.7 specify a topological group, for example an lcscH group acting measurably with an s-finite invariant measure.

### Exercise 4.5 (p. 98)

Exercise 4.5 gives convergence of rectangular covariance sums under the stated $`L^2`$ hypotheses. Delete the assertion of absolute convergence or impose additional summability assumptions.

### Exercise 6.3 (p. 144)

In Exercise 6.3 the triangular characteristic function is $`(1-|t|/r)_+`$.

### Exercise 6.4 (p. 144)

Exercise 6.4 requires continuity at zero. Restrict the exponent in the example to $`0 \lt c\le1`$.

### Hints to Exercises 6.5 and 6.9 (pp. 144, 145)

In the hint to Exercise 6.5 use the normalized triangular density $`r^{-1}(1-|x|/r)_+`$. In the hint to Exercise 6.9, where $`I`$ need not contain $`0`$, deduce $`\nu=\mu`$ from $`\tilde\nu=\tilde\mu`$ on the interior of $`I`$ by applying Fourier uniqueness to the measures tilted by $`e^{ax}`$, $`a\in I^\circ`$, which also gives $`\nu\mathbb R=1`$.

### Exercise 6.13 hint (p. 145)

The decoupling equivalence in the hint to Exercise 6.13 requires control of simultaneous jumps. Establish the multiple-jump condition before using the comparison, or prove the criterion directly by transforms.

### Exercises 7.1, 7.4 and 7.11 (pp. 159, 160)

In Exercise 7.1 use characteristic functions for general compound Poisson laws, reserving ordinary probability-generating functions for nonnegative integer jumps. In Exercise 7.4 restrict the positive power-law Lévy density to $`0 \lt p \lt 2`$; at $`p=2`$ the law is $`N(0,2)`$ with zero Lévy measure. Include $`\nu(dx)`$ in the integrability condition of Exercise 7.11.

### Exercise 8.9 (p. 181)

In Exercise 8.9, delete "and" before "let".

### Exercise 8.26 hint (p. 182)

In Exercise 8.26, choose a fixed $`u`$ by Fubini such that $`f(g(\xi,u))=\xi`$ almost surely and put $`h(x)=g(x,u)`$. Averaging directly in an arbitrary Borel space is undefined.

### Exercise 9.5 (p. 205)

In Exercise 9.5, read "sets $`A \subset \mathbb R_+ \times \Omega`$" for "sets $`A \in \mathbb R_+ \times \Omega`$".

### Exercise 9.11, statement and hint (p. 205)

In Exercise 9.11 use the observed atom $`\{M_s=0\}`$, since zero jumps can conceal $`\tau`$. The equivalent criterion is $`E[\xi 1_{\{s \lt \tau\le t\}}]=0`$ for all $`s \lt t`$.

### Exercise 10.10 (pp. 228, 229)

In Chapter 10 Exercise 10 the stated half-open intervals do not determine the point-process law when the measures have atoms. For simple processes with positive point times use the predictable intervals $`(\tau_{k-1},\tau_k]`$, and identify hazards only on reachable time and state regions.

### Exercise 11.9, time-homogeneity assertion and transition-kernel question (p. 252)

In Chapter 11 Exercise 9 the homogeneous transition-kernel assertion requires suitable joint measurability of $`(s,x)\mapsto\mu_{s,s+h}(x,B)`$ for every fixed $`h`$ and measurable $`B`$. The conditional-independence assertions in Exercises 5 and 9 require no such additional kernel claim.

### Exercise 11.12 (p. 252)

In Chapter 11 Exercise 12 add the alternative that all cyclic restrictions are transient, or assume recurrence of the original chain. Keep the invariant-probability and convergence conclusions in the positive-recurrent case.

### Hint to Exercise 11.17 (p. 252)

In the hint to Chapter 11 Exercise 17 choose a reachable set of minimal cardinality, or require strict descent whenever a proper reachable subset exists. Arbitrary successive choices need not produce an irreducible intersection.

### References to 12.10, 12.19, 12.20 and 12.24 (the last in Exercise 12.23) (pp. 263, 270, 275)

Refer to 12.10, 12.19 and 12.24 as theorems and to 12.20 as a corollary.

### Exercise 12.10 (p. 274)

Keep only the implication from mixture recurrence to component recurrence. Equal mixing of planar simple random walks on complementary coordinate planes gives a transient four-dimensional walk.

### Exercise 12.16 (p. 275)

In the hint to Exercise 12.16, read "Lemma 11.18" for "Proposition 11.18".

### Exercise 12.17 (p. 275)

In Exercise 12.17 take $`c`$ equal to the spacing mean and replace Lebesgue measure by counting measure. Replace the Poisson characterization by the geometric law on the nonnegative integers for equal delay and spacing distributions.

### Exercise 12.24 (p. 275)

Assume nonnegative durations and, for convergence, a non-arithmetic cycle law with finite positive mean. The limit is the mean on-duration divided by the mean cycle duration.

### Exercise 12.25 (p. 275)

For a renewal process including its initial point, set the forcing at zero to zero and retain the stated tail at positive times. Alternatively use the window $`(t,t+h]`$.

### Exercise 13.4 (p. 293)

Exercise 13.4 should concern the time-homogeneous Markov property of an ordinary renewal count with strictly positive i.i.d. spacings and with the initial deterministic point omitted. Delayed renewals and inhomogeneous Markov counts admit counterexamples.

### Exercise 13.7 (p. 294)

Exclude self-transitions for an embedding at actual jump times. General transient chains may instead be embedded at auxiliary event times allowing repetitions.

### Exercises of Chapter 14 (p. 319)

The exercise numbering of Chapter 14 jumps from 10 to 13: there are no Exercises 11 and 12.

### Hint to Exercise 15.11 (p. 343)

In Chapter 15 Exercise 11 replace the reference to Theorem 19.3 with Theorem 15.10.

### Exercise 15.14 (p. 343)

Restrict Exercise 15.14 to symmetric simple point processes. For finite base mass $`a`$ use the probability generating function $`z\mapsto\varphi(a(1-z))`$, reserving the half-line Laplace representation for infinite base mass.

### First assertion of Exercise 15.17 (p. 344)

In Exercise 15.17, assume in addition that the pre-separating class is closed under finite intersections. Otherwise two distinct diffuse measures can agree on the whole class.

### Exercise 15.18 (p. 344)

Exercise 15.18 should ask why ordinary Poisson characterization can fail at fixed atom sites. Theorem 15.10 already uses extended Poisson processes.

### Hint to Exercise 15.27 (p. 344)

Retain the divergent truncated square integral in the symmetrization hint. Divergence of the untruncated squared coefficients alone does not ensure escape from bounded intervals.

### Exercise 16.2 (p. 364)

In Exercise 16.2, obtaining the representation of Theorem 16.3 (ii) requires assuming in addition that $`X`$ is right-continuous in probability with $`X_0 = 0`$ (otherwise $`X_t = 1\{t \gt 1\}`$ is a counterexample), unless an initial term $`X_0`$ and a sum of right-hand jumps over $`s \lt t`$ are included.

### Exercises 16.3 and 16.4 (p. 364)

Require stochastic continuity in Exercise 4 and weak continuity at zero in Exercise 3 unless already included in the convolution semigroup convention.

### Exercise 16.8 (p. 365)

In Exercise 8, let $`\nu`$ denote the intensity of the Poisson component away from the fixed discontinuities. Restrict the conclusion concerning positive jump sizes to this component. Nonnegativity permits negative fixed jumps.

### Exercise 16.11 (p. 365)

Assume that the stable Lévy process and the stable subordinator are independent.

### Exercises 16.14 and 16.15 (p. 365)

In Exercises 16.14 and 16.15, assume $`M_0 = N_0 = 0`$ (or $`M_0 = N_0`$): the constant continuous martingales $`M \equiv 1`$ and $`N \equiv 0`$ have identical local characteristics $`(0, 0, 0)`$ and are therefore tangential, yet $`\Vert M^\ast \Vert_p = 1`$ and $`\Vert N^\ast \Vert_p = 0`$ for all $`p \gt 0`$.

### Exercise 17.8 (p. 390)

In Exercise 17.8, stability must be strict. Brownian motion with drift is weakly stable, but its subordination by a strictly 1/2-stable subordinator is not stable.

### Exercise 17.9 (p. 390)

Replace the last sentence of Exercise 9 by “Also show that $`Y_t=X\circ\tau_{[t]}`$ may fail to be time-homogeneous, even when $`(\tau_n)`$ is Poisson.” If $`K`$ is the transition kernel of the sampled chain, the step embedding is Markov with transition kernel $`K^{[t]-[s]}`$ from $`s`$ to $`t`$.

### Exercise 17.11 (p. 390)

For the generator construction in Exercise 17.11 require the bounded pseudo-Poisson generator to preserve $`C_0(S)`$. An arbitrary measurable jump kernel need not satisfy this condition.

### Hints to Exercises 18.2, 18.3 and 18.5 (p. 415)

In Chapter 18, Exercise 3, the hint should use $`[r,\tau]`$, and Exercise 5 should label the interpolated process $`A^n`$. In Exercise 2 the infinite clock uses the absorbed terminal value zero.

### Exercise 18.11 (p. 415)

In the hint to Exercise 18.11, read "Lemma 18.15" for "Proposition 18.15".

### Exercises of Chapter 18 (p. 416)

The Chapter 18 exercise numbering skips 22 between Exercises 21 and 23. Preserve the subsequent numbering when recording references.

### Exercise 18.23 (p. 416)

In Exercise 18.23, all predictable step processes of Chapter 18 vanish at $`t = 0`$, so $`Y_t = X_{(t-h)_+}`$ fails predictability at $`t = 0`$ for nonconstant $`\mathcal{F}_0`$-measurable $`X_0`$; include sets of the form $`\{0\} \times A`$ with $`A \in \mathcal{F}_0`$ in the generating $`\sigma`$-field.

### Exercise 18.28 (p. 416)

Exercise 28 requires a conditional filtration for which the martingale tests survive disintegration, for example a countably generated raw model augmented separately under each conditional law. Retaining unconditional null events can reveal the entire future on a conditional fiber.

### Exercise 20.3 (p. 462)

In Chapter 20 Exercise 3, the second stopping identity should read $`E M_\tau^2=E[M]_\tau`$.

### Exercise 20.14 (p. 462)

For a centered Lévy process $`X`$ with Lévy measure $`\nu`$, show that $`X\in\mathcal M_{\rm loc}^2`$ iff $`X`$ is a square-integrable martingale on every finite horizon, equivalently iff $`\int x^2\nu(dx) \lt \infty`$. In that case $`\langle X\rangle_t=t\,\mathrm{Var}(X_1)`$.

### Exercise 20.14 (p. 462)

In the hint to Exercise 20.14, "Corollary 15.17" is Theorem 15.17, and the reference seems to be out of date.

### Exercises 21.3 and 21.4 (p. 485)

In Exercises 21.3–4 take $`f\in C^\infty(\mathbb R)`$ for the displayed scalar Brownian motion. For global Malliavin smoothness require bounded derivatives or appropriate Gaussian integrability. Arbitrary smooth functions give the local version. In Exercise 4's hint replace $`(h\cdot\lambda)_{t_i}`$ by $`(h\cdot\lambda)_t`$.

### Exercises 21.6 and 21.8 (pp. 485, 486)

In Exercise 6 use a function on $`\mathbb R^n`$ evaluated at the listed Brownian times. In Exercise 8 take $`0 \lt t\le 1`$. In Exercise 21.8, write the derivative process as $`D_s\xi`$, $`s\in[0,1]`$, since $`t`$ is the fixed time.

### Exercise 22.2 (p. 503)

In Exercise 22.2, replace $`B_{\tau_n}`$ in the defining set by $`B_t`$ and remove the absolute value ($`B_t-B_{\tau_{n-1}}=1`$). With the two-sided condition the mean waiting time is one, not infinite.

### Exercises 22.8 and 22.10–22.12 (p. 503)

In Exercise 22.8, replace $`F^n_{n-1}`$ by $`F^n_{k-1}`$. In Exercise 22.10, condition (16), summed over an entire infinite random-walk row, is not necessary for approximation on the unit variance interval; restrict it, and the specializations in Exercises 22.11–22.12, to finite variance windows.

### Exercise 22.15 (p. 504)

In Exercise 22.15 the copies must have the law of the rescaled process $`(X^n_{\lfloor m_nt\rfloor})_{t\ge 0}`$ from Theorem 22.20.

### Hint to Exercise 23.4 (p. 527)

Replace “Theorems 5.31 and A5.4” by “Theorem 5.31 and Lemma A5.3 (ii)”. The latter supplies the Polish path space for the coupling theorem.

### Hint to Exercise 24.21 (p. 553)

The hint in Exercise 24.21 should refer to Theorem 23.6 instead of Corollary 23.6.

### Exercise 25.6 (p. 583)

In Exercise 25.6, read "Corollary 25.9" for "Theorem 25.9".

### Hint to Exercise 25.14 (p. 583)

In the hint to Chapter 25 Exercise 14, the composition operator is an isometry and need not be unitary. The fixed-space decomposition used there holds for contractions.

### Exercises 25.18, 25.25 and 25.26 (p. 584)

In Exercise 25.18 replace $`(\xi_k,\ldots,\xi_d)`$ by $`(\xi_k,\ldots,\xi_{k+d-1})`$. In Exercise 25.25 refer to Theorem 25.25 (ii′) instead of (ii). Exercise 25.26 requires a suitable path space with jointly measurable shifts, since measurability of the processes alone does not ensure the asserted equivalence on the full product path space.

### Exercise 26.2 (p. 609)

Chapter 26 Exercise 2 fails for general Markov kernels because a bounded harmonic function need not be measurable for the invariant sets. For bounded real functions require invariance of both $`f`$ and $`f^2`$, or restrict the assertion to composition operators.

### Exercise 26.4 (p. 609)

In Chapter 26 Exercise 4 replace $`L^1(\lambda)`$ by $`L^1(\nu)`$, using the underlying measure specified in the exercise.

### Exercise 26.8 (p. 609)

Chapter 26 Exercise 8 fails for measure-preserving transformations on the dissipative part. Restrict the invariance assertion to the region where the denominator sums diverge.

### Exercise 26.10, uniqueness of the invariant measure, and Exercise 26.17, first assertion (pp. 609, 610)

In Chapter 26 Exercises 10 and 17 restrict the invariant measures under consideration to $`\sigma`$-finite measures. Without that condition both Brownian uniqueness up to finite normalization and the Poissonization equivalence can fail.

### First suggestion in the hint to Exercise 26.15 (p. 609)

In Exercise 26.15, the first hint fails because the space-time process $`\tilde{X}_t = (X_t, s + t)`$ has deterministic time transitions concentrated on single fibers $`S \times \{s + t\}`$ and thus admits no positive transition density on $`(S \times \mathbb{R}_+)^2`$, so it is not regular. A valid regular example is $`R_t = \Vert Z_t\Vert^2`$ on $`[0, \infty)`$ for the planar process $`dZ_t = Z_t\,dt + dB_t`$.

### Exercise 26.17, second assertion (pp. 609, 610)

Restrict the implication from regularity of $`X`$ to regularity of its pseudo-Poisson process $`Y`$ to discrete state spaces with counting measure. In general the no-jump term gives a positive atom at every starting point, so this implication cannot be used without qualification to solve Exercise 14.

### Exercise 27.16 (p. 629)

Exercise 27.16 must assume independence between the exchangeable marks and the uniform binomial times. A single uniform time used also as its mark gives unequal mean increments on the two halves.

### Exercise 27.22 (p. 630)

In Exercise 27.22 denote the compensator by $`\hat\xi`$ and apply the Brownian time change to $`M-M_0`$ unless zero initialization is assumed.

### Exercise 28.10 (p. 658)

In Exercise 28.10, replace the circular hint by the observation that the measurable map from adjacency arrays to connectivity arrays commutes with vertex permutations.

### Exercise 29.1, second sentence (p. 682)

In Exercise 29.1 restrict the local-martingale extension to strictly increasing quadratic-variation clocks, or formulate the increase set through the time-changed local-time measure. The constant-zero martingale disproves the unrestricted assertion.

### Exercise 29.10 (p. 683)

Exercise 29.10 requires independence of the regenerative sets or a suitable joint regeneration hypothesis. Marginal regeneration alone does not suffice.

### Exercises 29.14 and 29.15 (p. 683)

In Exercise 29.14 restrict the first assertion to standard Brownian motion. Delete the final sentence of each exercise concerning the absolute-maximum process $`X^*`$.

### Exercise 30.2 (p. 707)

For an independent null array on the admissible continuity sets, Poisson convergence necessarily implies convergence of the summed hitting probabilities. Request a counterexample to sufficiency alone.

### Exercise 30.7 (p. 707)

In Exercise 30.7, cite Corollary 30.7 for thinning or Theorem 30.5 for scattering. The directing measure is $`\lambda\otimes\nu`$ in time–size order, equivalently $`\nu\otimes\lambda`$ in size–time order.

### Exercise 30.10 (p. 707)

In the hint to Exercise 30.10, read "Theorem 30.10" for "Corollary 30.10".

### Exercise 30.16 (p. 707)

Require a nonzero second-moment measure for failure of almost-everywhere spanning when $`2k \lt d`$. Use the almost-sure rank of a concatenated Gaussian matrix to establish generic spanning.

### Exercise 30.17 (pp. 707, 708)

Specify strictly positive finite offspring variance for the usual Kolmogorov and Yaglom asymptotics. Interpret the surviving clusters as genealogical families.

### Exercises 31.4, 31.7 and 31.8 (p. 731)

In Exercise 31.4 use the same spatial variable for integration and recentering, with shifts acting on the location coordinate. Specify the normalized ordinary and modified joint Palm probabilities in Exercises 31.7–8.

### Exercise 32.2 (p. 749)

Exercise 32.2 needs a path-regularity assumption such as right-continuity, or a conclusion asserting existence of a Brownian modification. Specify the initial law if standard Brownian motion is intended.

### Exercise 32.8 (p. 749)

In Exercise 32.8 the zero process is a strong solution. Uniqueness in law and pathwise uniqueness fail, and no strong solution has the nondegenerate Brownian law.

### Exercise 32.11 (p. 750)

In Exercise 32.11, both processes proposed in the hint are still time-inhomogeneous Markov processes under the definition of a Markov process in Chapter 11. Either ask for a solution that is not time-homogeneous Markov, or stop a Brownian motion $`W`$ at its first zero after time 1 only on the past event $`\{\sup_{s \le 1} W_s \gt 1\}`$.

### Exercise 32.13 (p. 750)

Replace the sign coefficient in Exercise 32.13 by the globally Lipschitz diffusion row $`(\cos x, \sin x)`$, comparing it with $`(1,0)`$. The one-point laws agree and the cross-variations differ.

### Exercise 33.3 (p. 770)

Exercise 33.3 concerns components of the complement of the singularity set. Their endpoints can be inaccessible, even when an absorbing law is assigned at a finite endpoint.

### Exercise 33.7 (p. 770)

Exercise 33.7 requires the inverse of the additive clock, with $`h`$ positive and continuous on the state interval. The resulting speed measure is $`h\nu`$, up to the possibly finite clock lifetime.

### Exercise 34.1 and second assertion of Exercise 34.3 (p. 798)

In Exercise 34.1 require the line segment $`I`$ to have positive length. In Exercise 34.3 prove the same convergence as $`\inf\{\lvert z\rvert:z\notin D\}\to\infty`$, uniformly for bounded $`t \gt 0`$ and distinct $`x,y`$ in a fixed compact or bounded set $`K`$. Points moving at a fixed distance from a receding half-space boundary retain a constant positive heat-kernel difference.

### Exercise 34.6 (p. 798)

In Exercise 34.6 prescribe constants $`p_1,\ldots,p_n`$, one for each of the $`n`$ sets.

### Exercise 34.12, second sentence (p. 799)

Stationary mixtures of arbitrary Gaussian process laws need not be reversible. The extension holds for mixtures of stationary real Gaussian processes.

### Exercise 35.2, statement and hint (p. 824)

Take $`b`$ to be a smooth section of $`\pi_1^*T^*S\otimes\pi_2^*T^*S`$ on $`S\times S`$. For $`b=\pi_1^*df\otimes\pi_2^*dg`$, require $`b[X,Y]=[f(X),g(Y)]`$. On the diagonal use $`b[X,X]=(b\vert_\Delta)[X]`$. In the hint use the bilinear form on $`S\times S`$ sending $`(u,v),(u',v')`$ at $`(x,y)`$ to $`b_{(x,y)}(u,v')`$, evaluated on $`(X,Y)`$.

### Exercises 35.9, 35.12 and 35.14 (p. 825)

Exercise 35.9 requires a nonconstant geodesic, and Exercise 35.12 requires covariance that is not identically zero as a measure. In Exercise 35.14 retain absolute continuity of all characteristics with respect to the replacement clock.

### Exercise 35.17, second sentence (p. 826)

In Exercise 35.17 the loss of isotropy under a metric change should be requested as an example in dimension at least two. The assertion fails for constant processes and in dimension one.

### Appendix Exercises 2 and 4 (pp. 850, 851)

In Appendix Exercise 2, read "but not linearly ordered" for "by not linearly ordered"; in the hint to Appendix Exercise 4, delete the repeated "for".

### Hint to Appendix Exercise 5 (p. 851)

In the hint to Appendix Exercise 5 assume that the convex body contains the origin in its interior to obtain a finite gauge. A bounded body's finite gauge cannot be linear in positive dimension.

## Misprints and references

### Definition of the generated or induced $`\sigma`$-field $`\sigma(f)`$, first paragraph (p. 16)

In the definition of the generated $`\sigma`$-field, replace the target $`\sigma`$-field $`\mathcal S_t`$ by $`\mathcal S_i`$.

### Proof of Lemma 2.20 (ii)–(iii) (pp. 46, 47)

In the proof of Lemma 2.20 (ii) end both outer argument tuples with $`\sigma_{i_m}`$. In (iii) use $`\sigma_{i_{\pi(k)}}`$ when permuting the selected indices.

### Proof of Theorem 2.22 (i), definitions preceding Theorem 2.23, proofs of Theorem 2.23 (i)–(ii) and Theorem 2.24 (pp. 48, 49, 50)

Replace “Proposition” by “Theorem” for 2.21 in 2.22 (i), 2.22 and 2.14 in 2.23 (i), 2.21 in 2.23 (ii), and 2.23 in 2.24. In 2.23 (ii) take $`A\in\mathcal B(\mathbb R)`$. Define $`F_t^d=\sum_{0 \lt s\le t}\Delta F_s`$ for $`t\ge0`$ and $`F_t^d=-\sum_{t \lt s\le0}\Delta F_s`$ for $`t \lt 0`$, and define $`\nu^a=\sum_{t\in\mathbb R}\nu\{t\}\delta_t`$.

### Proof of Theorem 3.7 (ii) (p. 63)

Replace “Theorem 3.6” by “Corollary 3.6” and replace the appeal to commutativity in Lemma 3.3 (ii) by associativity of dependent kernel products.

### Conclusion of the proof of Theorem 3.8 (p. 66)

In the conclusion of the proof of Theorem 3.8, replace $`S`$ by $`G`$ in the Riesz extension and compactness assertions.

### Lemma 3.11 (p. 69)

In the proof of Lemma 3.11, read "Theorem 3.10 (iii)" for "Lemma 3.10 (ii)".

### Proof of Theorem 3.12 (v) (p. 70)

In the proof of Theorem 3.12 (v), the equality $`(g\cdot\nu)\varphi = \nu`$ holds by part (i) rather than (ii), and $`\hat\nu\varphi g = \hat\nu S`$ follows from the normalization $`\varphi_s g \equiv 1`$ in (10) rather than from (i).

### Theorem 3.14 (pp. 71, 73)

In (ii), the integration domain should be $`B\times T`$, not $`B\times S`$ ($`S`$ is the group factor here).

**Checked in Lean:** [`MeasureTheory.Measure.exists_isEquivariant_eq_compProd_and_unique`](../Kallenberg/Invariance/Disintegration.lean).

### Proof of Theorem 4.23, definition of $`D_n`$ and the bound that follows (p. 95)

In the definition of $`D_n`$, replace $`k_1,\dots,k_n\in\{1,\dots,2^n\}`$ by $`k_1,\dots,k_d\in\{1,\dots,2^n\}`$. In the bound for the number of pairs $`(s,t)\in D_n^2`$ with $`|s-t|=2^{-n}`$, replace $`d\,2^{dn}`$ by $`2d\,2^{dn}`$, since the pairs are ordered: for $`d=1`$ and $`n=2`$ there are 6 such pairs, whereas the printed bound is 4. The rest of the proof is unaffected by the extra factor 2.

### Proof of Theorem 5.17, final paragraph (p. 111)

After the display for $`P\{|S_n| \gt r\}`$, replace 'the integrand tends to 0' by 'the integrand tends to 1', and 'the integral tends to 0' by 'the integral tends to 1'. The probabilities in the display are those of the events $`\{|\cdot| \gt r\}`$, which are the complements of the events $`\{|\cdot|\le r\}`$ considered just before.

### Proof of Theorem 5.27; proof of Corollary 5.33; Exercise 5.10 (pp. 117, 121, 122)

In the proof of Theorem 5.27, replace 'the distributions of $`\xi,\xi_2,\xi_2,\dots`$' by 'the distributions of $`\xi,\xi_1,\xi_2,\dots`$'. In the proof of Corollary 5.33, replace $`\mathcal P_{S^\infty}`$ by $`\hat{\mathcal M}_{S^\infty}`$, the notation introduced before Proposition 5.32. In Exercise 5.10, replace 'Proposition 5.12' by 'Theorem 5.12'.

### Theorem 6.16, statement and proof; proof of Theorem 6.13, (ii) $`\Rightarrow`$ (i) (pp. 137, 138)

In Theorem 6.16, replace $`\sum_j\xi_{nj}\to\xi`$ by $`\sum_j\xi_{nj}\to\zeta`$ (in distribution), and assume $`c\ge0`$. In the final paragraph of its proof, replace the two sums $`\sum_{nj}\xi_{nj}`$ by $`\sum_j\xi_{nj}`$. In the preceding paragraph, where the proof deduces convergence from Theorem 6.13, the case $`c=0`$ requires a separate argument by Chebyshev's inequality. In the last display of the proof of (ii) $`\Rightarrow`$ (i) in Theorem 6.13, replace $`E\lvert\xi\rvert^3`$ by $`E\lvert\zeta\rvert^3`$.

**Checked in Lean:** [`Kallenberg.tendstoInDistribution_gaussian_iff`](../Kallenberg/LimitTheorems/NullArrays.lean).

### Proof of Lemma 6.21, (i) $`\Leftrightarrow`$ (iii), last display (p. 143)

Replace $`B_0^c`$ by $`B_r^c`$ in the term $`\|f\|(\mu_n+\mu)B_0^c`$.

### Paragraph following Proposition 7.2, proofs of Corollaries 7.4 and 7.9, Theorem 7.10, Corollary 7.13 and Theorem 7.14, and Exercises 7.6–7.8 (pp. 148, 150, 155, 157, 160)

Cite Proposition 7.2 (iii) in 7.4 and 7.9. In 7.9 use the associated compound Poisson sums $`\sum_j\tilde\xi_{nj}`$ with characteristics $`(0,m_nb_n,m_n\nu_n)`$, and cite Theorem 7.7 (ii). In 7.10 cite Proposition 7.2 (ii) and Theorem 7.7 (ii) for the symmetric sums, and Proposition 7.2 (i) and Theorem 7.7 (iii) for the squared sums. In 7.13 use $`\sum_j(\tilde\eta_{nj}+b_{nj})`$. Cite Proposition 7.11 after 7.2, in 7.13 and in 7.14, using Theorem 7.7 (ii) in 7.14. In Exercises 6, 7 and 8 cite Theorem 7.10, Proposition 7.2 and Proposition 7.11, respectively.

### Proof of Lemma 7.3 (p. 149)

In Lemma 7.3 both prefactors in the integrated tail estimate are 2a.

### Text between Corollary 7.6 and Theorem 7.7 (p. 152)

In the two remarks after Corollary 7.6, read "Corollary 7.6" for "Theorem 7.6".

### Before Lemma 8.2, after Theorem 8.5, proofs of Lemma 8.7 (i), Lemma 8.16 and Proposition 8.20, and Exercise 8.24 (pp. 166, 168, 169, 176, 177, 182)

Before Lemma 8.2 use the conditional expectation symbol, after Theorem 8.5 use conditional disintegration (3), and in Lemma 8.7 (i) take $`g`$ on $`U`$. Cite Theorem 8.9 in the proofs of Lemma 8.16 and Proposition 8.20 and use $`f(\tilde\eta,\gamma)`$ in Exercise 8.24.

### Proofs of Lemmas 9.5 and 9.8 (pp. 189, 190)

In Lemma 9.5 the discrete union equals $`\{X_\tau\in B,\tau\le t\}`$. In Lemma 9.8 read $`A'\in\mathcal F_{t+}`$.

### Proof of Corollary 9.15, definition of the elementary stochastic integral following it, and hints to Exercises 9.7 and 9.18 (pp. 194, 205, 206)

Replace “Lemma 9.14” by “Corollary 9.14” in the proof and Exercise 7, and “Proposition 9.16” by “Theorem 9.16” in Exercise 18. On a general time scale define $`(V\cdot X)_t=\sum_{k\le n}\eta_k(X_t-X_{t\wedge\tau_k})`$, omitting the integral notation with lower endpoint zero.

### Proofs of Theorem 11.4 and Lemma 11.25 (pp. 236, 250)

In Theorem 11.4 index the projective family from $`t_1`$ through $`t_n`$. In Lemma 11.25 use $`S`$ for the state space in the convergence assertion.

### Proof of Corollary 12.20 (p. 270)

In the proof of Corollary 12.20, use Theorem 12.19 at both references, consistently with the designation in the statement.

### Proof of Lemma 12.22 and proof of Theorem 12.21 for $`0 \lt m \lt \infty`$ (pp. 271, 272)

In Lemma 12.22 use $`\sigma`$ consistently for the coupling stopping time and denote the second initial law by $`\tilde\nu`$. In the finite-positive-mean proof of Theorem 12.21 the limiting delay $`\alpha`$ also has law $`\tilde\nu`$.

### Definition of the exponential distribution (p. 278)

The exponential survivor with positive rate $`c`$ is $`\exp(-ct)`$.

**Checked in Lean:** [`Kallenberg.hasLaw_jumpTime_one`](../Kallenberg/JumpProcess/Basic.lean).

### Construction preceding Theorem 14.4, proof of Theorem 14.11, Ornstein–Uhlenbeck example on printed p. 312, and symmetrization formula preceding Lemma 14.22 (pp. 300, 305, 312, 313)

Before Theorem 14.4 write $`k=\sum_j c_jh_j`$, not $`j`$. In the proof of Theorem 14.11 take test functions on $`(\mathbb R^d)^k`$, not $`\mathbb R^k`$. In the Ornstein–Uhlenbeck example on printed p. 312 define $`X_t`$ for every $`t\in\mathbb R`$. Before Lemma 14.22 take $`t_1,\dots,t_n\in I=[0,1]`$, not $`\mathbb R_+`$.

### Proposition 14.7 and Theorem 14.11 (pp. 302, 303, 305)

Before Proposition 14.7 and Theorem 14.11, read "Theorem 11.5" for "Proposition 11.5"; in the proof of Proposition 14.7, read "Theorem 8.12" for "Proposition 8.12" (twice).

### Proof of Proposition 14.19 (p. 311)

The sine product enters the covariance integral with a plus sign, giving the cosine of the difference.

### Statement of Theorem 15.3 (i) and proof of Theorem 15.3 (ii) (pp. 325, 326)

In Theorem 15.3 (i) the transformed process takes values on $`T`$. The concluding reference in the proof of (ii) should be Lemma 15.2 (iii).

**Checked in Lean:** [`Kallenberg.isCoxProcess_of_isKernelTransform`](../Kallenberg/PointProcesses/LaplaceTransforms.lean).

### Prose preceding Theorem 15.10 and prose immediately preceding Corollary 15.12 (pp. 331, 333)

In both passages replace “Corollary 15.17” by “Theorem 15.17”. The latter reference concerns the equivalence with Corollary 15.12 (v).

### Proofs of Proposition 15.20 and Theorem 15.21, and Exercises 15.5, 15.6 and 15.8 (pp. 339, 341, 342, 343)

In the proof of Proposition 15.20 and in Exercises 15.5 and 15.6, read "Theorem 15.3" for "Proposition 15.3"; in the proof of Theorem 15.21, read "Proposition 15.20" for "Lemma 15.20"; in Exercise 15.8, read "Theorem 8.12" for "Proposition 8.12".

### Proof of Lemma 16.21 (iii)–(iv) (p. 361)

In Lemma 16.21 (iii) use $`\theta_t`$ in the first conditional expectation. In (iv) refer to the compensated martingales established in (iii).

### Theorem 16.22 header (p. 361)

The attribution in Theorem 16.22 should give the surname Hitczenko.

### Proof of Lemma 17.3 (p. 370)

In Lemma 17.3 the final term in the conditional second-moment expansion should be $`+T_h(f^2)`$.

### Proofs of Lemma 17.7 and Theorem 17.15 (pp. 373, 380)

In the proof of Lemma 17.7 read $`R_\nu f\to R_\lambda f`$ (not $`R_\lambda`$). In the proof of Theorem 17.15, on the exceptional null set redefine $`X`$ to be the state $`\Delta`$, not 0.

### Introduction to Chapter 18 (p. 395)

The Chapter 18 introduction should describe the Chapter 21 extension as allowing anticipating integrands.

### Proof of Proposition 18.17 (p. 407)

In Proposition 18.17, bound the running maximum of $`Y^n`$ by $`Y_t^*`$.

### Proof of Theorem 18.18 and paragraphs immediately preceding and following Theorem 18.21 (pp. 408, 410)

Replace “Proposition 18.14” by “Lemma 18.14” in both places and “Corollary 18.21” by “Theorem 18.21” after its proof. In the proof of Theorem 18.18 write $`(\{f_n'(X)-f'(X)\}^2\cdot[M])_t\to0`$.

### Discussion following Theorem 19.6 (p. 422)

After Theorem 19.6 cite Theorem 19.4 for the time change and describe the singularity of $`\log(1+z)`$ at $`-1`$ as a logarithmic branch point.

### Proofs of Theorem 19.11 and Lemma 19.12 (pp. 426, 427)

In Theorem 19.11 cite Theorem 9.16 (i). In Lemma 19.12 use $`L^2(\mathbb R_+)`$ for the deterministic integrands and Borel subsets of $`\mathbb R^{dn}`$ for the $`n`$-time cylinder sets.

### Theorem 19.13 (p. 427)

The Brownian motion in Theorem 19.13 should have $`n`$ coordinates and take values in $`\mathbb R^n`$, matching the columns of $`V`$.

**Checked in Lean:** [`Kallenberg.exists_isStandardExtensionBy_brownian_isStochasticIntegral`](../Kallenberg/BrownianCalculus/Representation.lean).

### Proof of Proposition 19.14 (p. 428)

In Proposition 19.14, integrate the marks defining $`Y^k`$ over $`K`$ and the time variable defining $`\hat Y_\infty^k`$ over $`(0,\infty)`$. The exponential product runs from $`k=0`$ through $`n`$.

### Statement and proof of Proposition 19.15 (p. 429)

Replace both occurrences of “Lemma 19.14” by “Proposition 19.14” and “Lemma 10.25” by “Proposition 10.25.” At the start of the proof specify $`V_j(t,x)=1_{B_j}(Y_j(t,x))-\mu_j(B_j)`$, $`1\le j\le m`$.

### Final line of the proof of Proposition 19.15 (pp. 429, 430)

In the final line of the proof of Proposition 19.15, replace $`\mathbb R^T`$ by $`\mathbb R^S`$ to match the index set $`S`$ of $`U`$ and $`\rho`$ in the statement.

### Proof of Theorem 20.7 (p. 446)

The coordinate index $`k`$ ranges from 1 to $`d`$, not $`n`$. For formula (4), cite the associativity of general semimartingale integrals, Theorem 20.4 (i), instead of relying on Theorem 20.2 (iii) alone.

### Uniqueness proof of Theorem 20.8, definition of $`A_t`$ (p. 448)

In the definition of $`A_t`$ in the uniqueness proof of Theorem 20.8, replace both occurrences of $`\Delta X_t`$ within the summand by $`\Delta X_s`$.

### Proofs of Lemmas 21.2 and 21.5 (pp. 467, 468)

In Lemma 21.2 replace $`\partial_i g(\zeta\bar k)`$ in the first display by $`\partial_j g(\zeta\bar k)`$, and $`\partial_i(f\circ T)(\zeta\bar k)`$ in the double sum by $`\partial_i f(T(\zeta\bar k))`$. In Lemma 21.5 use $`h_1,\ldots,h_m`$ and $`\bar g=(g_1,\ldots,g_n)`$, and replace $`\partial_jg_i(\xi)`$ by $`\partial_jg_i(\zeta\bar h)`$.

### Theorem 21.20 (ii) (p. 475)

In Theorem 21.20 (ii), read $`t \mapsto D^*(D_t X)`$ for $`t \mapsto D^*(D_t X_s)`$: the divergence acts in the variable $`s`$.

### Statement of Theorem 22.17 (p. 500)

In Theorem 22.17, delete the repeated $`M^n`$ and denote the row filtration by $`\mathcal F^n`$, consistently with (16).

### Statement and finite-dimensional convergence argument in the proof of Theorem 22.20 (p. 502)

The approximation in Theorem 22.20 uses the Brownian motion $`B^n`$. In the finite-dimensional convergence argument, use $`m`$ for both the number of times and the dimension of the tuple.

### Lemma 23.1 (pp. 506, 507)

In the proof of Lemma 23.1, read "$`x(t) = y(t)`$ for all $`t \in T'`$" for "for all $`t' \in T'`$".

### Theorem 23.2 (pp. 507, 508)

In the proof of Theorem 23.2, read "$`k_1, k_2, \ldots`$" for "$`k_1, k_1, \ldots`$".

### Theorem 23.9 (i) (p. 513)

In the proof of Theorem 23.9, read "Theorem 23.8" for "Lemma 23.8".

### Discussion preceding Lemma 24.8 and Exercise 24.16 (pp. 538, 553)

Replace $`\Lambda(u)=Ee^{u\xi}`$ by $`\Lambda(u)=\log Ee^{u\xi}`$ in the discussion and $`\Lambda(u)=Ee^{u\xi_{kj}}`$ by $`\Lambda(u)=\log Ee^{u\xi_{kj}}`$ in Exercise 16. The logarithm is needed for the conjugate rate function.

### Upper-bound proof of Theorem 24.10 (i) (p. 541)

In the proof of Theorem 24.10 (i), replace $`=`$ by $`\le`$ on the last line of the upper-bound display, since $`f(x) - I(x) + n^{-1}`$ need only be at most $`-n + n^{-1}`$ outside $`\bigcup_{j \le m} B_j`$.

### Introduction to Part VIII (p. 555)

The opening overview of Part VIII should refer to Chapter 25 instead of Theorem 25.

### Proof of Lemma 25.4 (p. 560)

In Lemma 25.4, use $`T^{-k}J'`$ inside the union over $`k\ge n`$. This gives the invariant limsup representative.

### Final paragraph of the proof of Theorem 25.21 (p. 573)

In the final paragraph of the proof of Theorem 25.21, the invariant limiting variable is $`\eta`$. Replace the reference to invariance of $`\xi`$ by invariance of $`\eta`$.

### Proof of Lemma 26.6, introduction to Lemma 26.7, and hint to Exercise 26.9 (pp. 592, 609)

In the introduction to Lemma 26.7 and the hint to Chapter 26 Exercise 9, replace $`U`$ by the filling operator $`F`$. In Lemma 26.6 choose the first positive partial sum of the positive parts to obtain a positive summand.

### Proof of Corollary 27.3, first display after (2) (p. 615)

Replace $`f\{g(\tilde\alpha),\tilde\zeta_1\}`$ by $`h\{g(\tilde\alpha),\tilde\zeta_1\}`$.

### Proof of Proposition 27.9 (p. 620)

In Proposition 27.9 the dyadic directing measures are probability measures on $`\mathbb R^d`$.

### Reverse implication in the proof of Theorem 27.12 (p. 623)

Replace “Lemmas 23.15 and 27.13” by “Theorem 23.15 and Lemma 27.13”, and replace “(22)” in the final sentence by “(11)”. In the uniqueness argument, use the measurability of the directing pair $`(\alpha,\nu)`$ as a function of $`Y`$. Take $`\sigma=\sqrt{\nu\{0\}}`$ and recover the nonzero jump coefficients up to order.

### Proof of Lemma 28.11 (ii) and (iv) (pp. 641, 642)

In Lemma 28.11 (ii) restore $`f`$ around the intermediate tuple and end with $`f(\hat\xi_{k\circ J})`$. In part (iv) use arbitrary finite permutations of $`\mathbb N`$.

### References on pp. 670 and 690 (pp. 670, 690)

In the proof on p. 670 (Chapter 29) and in the text on p. 690 (Chapter 30), read "Theorem 15.3" for "Proposition 15.3".

### Proof of Corollary 29.18, immediately before (10) (p. 676)

In Corollary 29.18 cite Theorem 29.17 for the Ray–Knight identification used to obtain positivity, in place of the reference to 18.16.

### Theorem 29.23 (p. 680)

In the proof of Theorem 29.23, read "$`(A^\alpha_{h_n} - A^\alpha)^* \to 0`$" for "$`(A^\alpha_{h_n} \to A^\alpha)^* \to 0`$".

### Theorem 30.3 (p. 688)

In the proof of Theorem 30.3, the first norm in the sum $`\sum_j E(\|\xi_n\|; \|\xi_{nj}\| \gt 1)`$ should be $`\|\xi_{nj}\|`$.

### Proofs of Theorems 30.10, 30.11 (i)–(ii), and 30.12 (i)–(ii) (pp. 691, 692, 693, 694)

In 30.10 use $`\theta_{-s}`$ in the opening integral. In 30.11 (ii) use $`\theta_{-s}`$ and $`\theta_{-t}`$ in the convolution estimates. In (i) write $`\bar\xi_k\lesssim k`$ before (2). In 30.12 (i), writing $`\check\mu`$ for reflection, use $`(\xi*\nu_n)f_k=(\xi*\nu_n*\check\lambda_h)g_k=\xi(\check\nu_n*\lambda_h*g_k)`$. In (ii) handle $`\bar\xi=0`$ separately before dividing by $`\bar\xi`$, replace the first equality in the expected variation estimate by $`\le`$, and restrict the local variation estimates to bounded Borel sets $`B`$.

### Theorem 30.18 (p. 700)

In the proof of Theorem 30.18, read "$`\eta\circ\pi^{-1} \ll \lambda_k`$" for "$`\eta\circ\pi^{-1} \ll \mu`$".

### Lemma 30.21 (ii) (p. 703)

In the proof of Lemma 30.21 (ii), replace $`E\chi_n^r`$ by $`E\kappa_n^r`$, the expected number of clusters hitting the ball.

### Definition of the Voronoi cell immediately before Theorem 31.3 (p. 711)

Before Theorem 31.3, define the Voronoi cell by $`V_0(\mu) = V_\mu`$ to agree with the notation used in Theorems 31.3 and 31.5.

### Theorem 31.3 and Corollary 31.11 (pp. 712, 721)

In the proof of Theorem 31.3, read "Lemma 30.9" for "Theorem 30.9"; in the proof of Corollary 31.11, read "Theorem 31.10" for "Proposition 31.10".

### Theorem 31.5 (iii) (pp. 714, 715, 716)

In Theorem 31.5 (iii), the test function $`f`$ is applied to $`\eta`$ taking values in $`T`$, so its domain should be $`T`$ rather than $`\mathcal{N}_d`$, matching the proof.

### Proof of Corollary 31.11, conditional Palm notation immediately before Theorem 31.12, and Theorem 31.12 and its proof (pp. 722, 723)

Write $`-\log Ee^{-\xi f}=-\int_0^1\varphi'(t)/\varphi(t)\,dt`$. In the two definitions after setting $`t=\eta`$, use $`P(\cdot\Vert\xi\mid\eta)_{\eta,s}`$ and $`P(\cdot\mid\eta\Vert\xi)_{s,\eta}`$, respectively. Use $`E_{\mathcal F}\xi`$ as the supporting measure for the conditional Palm kernel, retaining the fixed $`\nu`$ for the ordinary Palm kernel.

### Proof of Theorem 32.14 (p. 748)

In the proof of Theorem 32.14 (page 748), "$`\nu_{x,w}D\equiv 1`$" should be "$`\nu_{x,w}\in D`$": $`D`$ is the set of degenerate measures.

### Proof of Theorem 34.22 (ii), first display on the page (p. 791)

In the Portmanteau display of Theorem 34.22 replace equality after the limsup by less than or equal to.

### Lemma 34.26 (p. 792)

In the proof of Lemma 34.26, Fatou's lemma yields $`T_t f(x) = E_x\{f(X_t); t \lt \zeta\} \le f(x)`$; the inequality is omitted in print.

### Footnote 6 of Chapter 35 (p. 804)

In footnote 6 of Chapter 35, read $`\langle\alpha, dX\rangle`$ for $`\langle d\alpha, dX\rangle`$ in the first integral.

### Proof of Theorem 35.10, (i) $`\Rightarrow`$ (iii) and (iii) $`\Rightarrow`$ (ii) (p. 811)

In 35.10 cite 35.1 (iii), start $`B`$ at the tested parameter $`r`$, and use $`\gamma(B)`$ as the source martingale. Compare the two Hessian contractions with twice $`f(\psi(B))`$, retaining $`f`$ in the target Hessian.

### Lemma A2.4 (p. 831)

In Lemma A2.4 (iii), the added point must satisfy $`\Delta \notin S`$.

### Lemma A4.5 (i) and opening hypothesis of Theorem A4.10 (pp. 837, 838)

In Lemma A4.5 (i), read $`z \in M^\perp`$. In Theorem A4.10, the invariance hypothesis is $`\mu \circ T^{-1} = \mu`$.

### Proof of Theorem A5.7, sentence preceding (7) and final sentence (p. 843)

The contradiction at the end of Theorem A5.7 establishes that condition (4) holds for $`A`$. In the sequence of three times preceding (7), the first time is $`s_n`$.

### Proof of Theorem A5.7, sentence preceding (7), inequality following (8), and final sentence (p. 843)

In A5.7 use $`s_n`$ and the summed-coordinate term $`\lvert a+b\rvert\wedge\lvert a'+b'\rvert`$ for successive increments of two coordinates. The concluding assertion is that (4) holds for $`A`$.

### Proof of Theorem A6.1 (i)–(iii), continuity and converse arguments, and proof of (ii), distance estimates (p. 844)

In the display for $`\rho(s,F) \gt r`$, replace $`\overline{B_s^r}`$ by the closed metric ball $`\{t:\rho(s,t)\le r\}`$. In the converse argument replace both occurrences of $`\notin\varnothing`$ by $`\ne\varnothing`$. Take finite covering radii, for example $`r_s=\min\{1,\rho(s,F)/2\}`$. In (ii) use the truncated distances $`\rho(s,F)\wedge m`$ for all positive integers $`m`$ to handle the empty set.

### Pullback and Riemannian metric paragraphs after Lemma A7.3, and coordinate identities before Theorem A7.4 (pp. 849, 850)

For $`\varphi:S\to S'`$, replace “on $`S`$” by “on $`S'`$” in the description of the forms being pulled back. Define the metric norm on each $`T_xS`$. In the coordinate identities specify $`\hat f_i=\rho_{ij}\hat f^j=\partial_i f`$.
