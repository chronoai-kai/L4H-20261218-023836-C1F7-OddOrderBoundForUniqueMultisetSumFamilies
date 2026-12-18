# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Odd-order bound for unique multiset sum families

## Original statement

    Let $n$ be a positive integer. If a finite abelian group $G$ of odd order carries a family of $n$ elements with unique multiset sums, then $|G| \ge 2^n-1$.

## Source or original work

    Vadim Genkin, Unique multiset sums in finite abelian groups: odd order, gluing, and the small cases, arXiv:2612.19109v1, posted 1 December 2026. The manuscript is dated November 2026. Section 9, Conjecture 22, is on printed page 10. Definition 1 is on printed page 1. Proposition 14 proves that the powers-of-two family attains the bound in a cyclic group for every positive family size. Theorem 15 gives the sharp bounds for sizes three and four, and Sections 7 and 8 report verification through size seven.

## Definitions and assumptions

    Write $G$ additively and let $g=(g_0,\ldots,g_{n-1})$ be the family. It has unique multiset sums if, for every vector $k=(k_0,\ldots,k_{n-1})$ of nonnegative integers, the conditions $\sum_{i=0}^{n-1} k_i=n$ and $\sum_{i=0}^{n-1} k_i g_i=\sum_{i=0}^{n-1}g_i$ imply $k_i=1$ for every $i$. Here $k_i g_i$ is repeated addition in $G$.
