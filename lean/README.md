# Lean proofs for compact abelian extensions

[Splitting and complexity of abelian extensions of compact groups](../paper.pdf), version 1.0. The directory contains thirteen proof modules, one aggregate import and 49 named statements.

## Lean 4.37.1

14 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

The following 2 declarations now depend on `Classical.choice`.

* `CompactExt.block_iff`
* `CompactExt.extend_below`

The following 6 declarations now depend on `Classical.choice` and `Quot.sound`.

* `CompactExt.comparison_injective`
* `CompactExt.comparison_kernel`
* `CompactExt.comparison_split`
* `CompactExt.comparison_step`
* `CompactExt.delta_kernel`
* `CompactExt.reach_sub`

The following 2 declarations now depend on `Quot.sound`.

* `CompactExt.comparison_surjective`
* `CompactExt.split_iff_lift`

39 previously checked axiom sets are unchanged.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/compact-abelian-extensions/tree/711739f110b4f7cf8f0aeb13a242dcb2f4e6747a).

## Verified identities and their hypotheses

* [Exact](CompactExt/Exact.lean) proves the kernel and splitting identities for a commutative square of additive maps with the lifting and detection hypotheses in Section 3. [Comparison](CompactExt/Comparison.lean) proves the compatible kernel and surjectivity assertions in the countable inverse limit, assuming exactness at one level and surjectivity on the relation groups. The hypotheses for the character matrices are proved in the manuscript.
* [Tower](CompactExt/Tower.lean) proves surjectivity of the difference operator from the Mittag–Leffler condition via nonempty affine sets of reachable initial values. [Diagonal](CompactExt/Diagonal.lean) proves the converse for towers of countable abelian groups. It enumerates all possible initial values at a level and excludes them successively at strict drops. The equivalence is `CompactExt.diff_surj_iff_ml`. [Lift](CompactExt/Lift.lean) proves that sufficiently late images are exactly the images of coherent families. This is the tower argument of Proposition 4.1 and the uniformity used in Sections 6 and 7.
* [Localize](CompactExt/Localize.lean) proves the criterion for a null sequence to be a sequence of successive differences of a null sequence. It uses integral numerators and annihilation in the discrete quotients. The construction of a continuous section of the localization map is in Section 5.
* [Null](CompactExt/Null.lean) proves that lifting null sequences under arbitrary positive integer multipliers is equivalent to divisibility and the uniform small-root condition for a decreasing basis starting at the whole group. [Retracts](CompactExt/Retracts.lean) relates this condition to the uniform lift tests for a set of orders cofinal under divisibility.
* [Heights](CompactExt/Heights.lean) treats the minimal-order witness and the stabilization of powers. [Gaps](CompactExt/Gaps.lean) proves the identity for a missing exponent and its iteration through an interval with no witnesses. The identification of a witness with a compact direct factor uses duality in the text. [Profiles](CompactExt/Profiles.lean) verifies iteration of uniform division, transfer under one linear bound, and the single-prime comparison of stationary images.
* [Pullback](CompactExt/Pullback.lean) proves the pointwise identities for the algebraic lifting obstruction of Section 9. A kernel-valued primitive exists precisely when the homomorphism lifts. [Rows](CompactExt/Rows.lean) checks the compactness argument giving a common cutoff in a column and the converse continuity step from finite dependence.

## Scope

The statements concern the indicated parts of the proofs. The measurable and pointwise comparison, Pontryagin duality, the infinite constructions of separating groups, and the Borel class and transfinite arguments are in the paper. The [finite tests](../check/verify.py) are independent computations.
