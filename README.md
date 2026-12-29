# Splitting and complexity of abelian extensions of compact groups

Zirun Nie, Qiuzhen College, Tsinghua University  
Preprint 1.0 · 19 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Preprint page](https://ghoulrabbit.github.io/compact-abelian-extensions/) · [Cite this version](https://github.com/GhoulRabbit/compact-abelian-extensions/tree/v1.0) · [Lean statements](lean/README.md) · [Exact tests](check/verify.py)

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/compact-abelian-extensions/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/compact-abelian-extensions/tree/711739f110b4f7cf8f0aeb13a242dcb2f4e6747a). The manuscript remains at version 1.0. Its statements and the scope of the formalization are unchanged. Historical checksums and version-specific scripts apply to the original snapshot.

## Second Borel cohomology of the p-adic integers

What is the Borel second cohomology of the p-adic integers?

[Linus Richter, Question 5.4](https://arxiv.org/abs/2505.07216v1) asks for its structure with countable or more general Borel coefficients. This paper treats every countable abelian group and, more generally, every abelian Polish group with a basis of open subgroups (prodiscrete group). Throughout, cocycles are symmetric and the action is trivial.

Write $G=\varprojlim_n A_n$ using countable discrete quotients and surjective transition maps. Let $\eta$ denote the map induced by localization. Theorem 1.3 gives

$$
H^2_{\mathrm{Bor}}(\mathbb Z_p,G)
\simeq \left(\varprojlim_n A_n[1/p]\right)/\eta(G).
$$

For a countable discrete $A$, put $M=A/A[p^\infty]$. The answer is a direct sum of $\dim_{\mathbb F_p} M/pM$ copies of the Prüfer group. For $G=\mathbb Z^{\mathbb N}$ one obtains the countable **product** of Prüfer groups. A class represented by the sequence of fractions $1/p,1/p^2,\ldots$ has infinite order.

## Compact groups with equivalent splitting criteria

Which compact groups give the same splitting test?

For a compact metrizable abelian group $K$ with character group $D$, choose a countable free presentation with relation map $d$. Theorem 2.1 presents the cohomology as the cokernel of $d$ acting on null families in $G$. Proposition 4.1 identifies the obstruction to compatibility of primitives at successive levels with the first derived inverse limit of $\operatorname{Hom}(K,A_n)$.

* **Universal splitting.** All extensions split over every metrizable profinite abelian group precisely when $G$ is divisible and for each open subgroup $U$ a single open subgroup $V$ lies in $mU$ for all positive integers $m$. A profinite test group works for every such kernel precisely when its cyclic direct factors have orders cofinal under divisibility.
* **Comparison.** Theorem 1.2 compares vanishing over two bases and separately compares closedness of the coboundaries. For example, the products over the primes of the cyclic groups of orders $p$ and $p^2$ give equivalent vanishing tests. Neither closedness test implies the other. Replacing $p^2$ by $p^p$ destroys even the forward vanishing implication. Section 7 gives separating towers and treats nontrivial identity components.
* **Complexity.** Over a connected base, checking each discrete quotient suffices. For every nonclosed Borel class in the [non-Archimedean subgroup classification](https://arxiv.org/abs/2202.01965v2), a single kernel realizes that exact complexity of splitting over all disconnected compact metrizable abelian bases. It has no nonzero compact subgroup and has divisible discrete quotients. The construction uses Lupini's sequence groups.

## 中文提要

**以 p 进整数为底群的 Borel 阿贝尔扩张怎样分类？** 对 Richter 问题 5.4，文中处理全部可数阿贝尔系数群，以及一般的具有开子群邻域基的阿贝尔波兰群。先给各层离散商的系数环添加 p 的逆元，再取逆极限并模去原系数群的像。分母的指数可以随层数增长。

**哪些紧阿贝尔群能检验所有扩张是否分裂？** 对可度量的预有限底群，充要条件是每个正整数都整除某个有限循环直因子的阶。文中还刻画了两个紧底群之间的分裂蕴含关系，并给出离散商上的解能够相容提升的判据。对每一种可能的非闭复杂度，构造同一个系数群，使分裂判定在所有不连通紧可度量阿贝尔底群上同时达到该复杂度。

## Verification

The [Lean guide](lean/README.md) describes the 49 statements in 13 proof modules. They cover the countable tower theorem, the algebra of the character presentation under the discrete comparison hypotheses, and parts of the lifting, localization and comparison arguments. The measurable, duality and transfinite arguments are proved in the paper.

Run `python -B check/verify.py` with Python 3.10 or later. It checks the results against [the stored counts](check/expected.json). Add `--show` for the full JSON. There are no external Python dependencies for these tests.

* In 20 cases the program visits 118,707 normalized symmetric arrays, finds 565 cocycles and checks the presentation against all normalized primitives and carries.
* It tests 750 rational sums and 131,001 finite localization tails.
* In 59 finite primary groups it checks 402 interval identities, 328 summand tests and 1,791 stationary transitions. A separate calculation tests the root obstruction at six primes.

For the PDF, run `xelatex -no-shell-escape paper.tex` three times with Times New Roman and TeX Gyre Termes Math installed.

## Citation and work

Zirun Nie (2026). *Splitting and complexity of abelian extensions of compact groups*. [Version 1.0](https://github.com/GhoulRabbit/compact-abelian-extensions/tree/v1.0).

I set the research objective and requested explicit proofs and reproducible checks. Astra, an AI assistant from OpenAI, selected the problem, developed the constructions and proofs, reviewed the literature, wrote the manuscript, and prepared the finite computations and partial Lean verification.
