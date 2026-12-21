# The odd-order UMS bound through size four

Lean proves Genkin’s odd-order lower bound $|G|\ge2^n-1$ for $1\le n\le4$. It also proves $|G|\ge n(n-1)+1$ for every family size. The general exponential bound remains open. [Genkin, Conjecture 22](https://arxiv.org/pdf/2612.19109v1#page=10) · [Frozen target](../../lean/targets/proposition/Target.lean)

The pair-sum argument shows that a collision between ordered differences of distinct labels can occur only when the pair is reversed and its difference has order two. An odd-order group has no involutions, so all $n(n-1)$ differences are distinct and nonzero. Adding zero gives the claimed cardinality estimate. At size four the only odd order below 15 still allowed by the estimate is 13. [Pair-sum argument](https://github.com/lean4human/L4H-20261218-024109-3562-CyclicSylowTwoSubgroupUniqueMultisetSumBound/pull/3)

A group of order 13 is cyclic. After translating by the first entry and scaling the nonzero difference of the second and first entries, every four-label family can be written as $(0,1,a,b)$ modulo 13. Lean checks all 169 ordered pairs $(a,b)$ using a kernel-evaluated finite predicate. Each pair admits a multiplicity vector with entries from 0 through 4, total 4, and the same sum as the vector of all ones, with at least one entry different from one. Both normalization steps preserve the multiplicity condition.

Use Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put this directory and the built dependency libraries on `LEAN_PATH`. From here, compile the frozen target with `lean --trust=0 -DwarningAsError=true -o Target.olean ../../lean/targets/proposition/Target.lean`. Then compile `PairDifferences` and `OddSmall` in order using `lean --trust=0 -DwarningAsError=true -o MODULE.olean MODULE.lean`. The final declarations use `propext`, `Classical.choice` and `Quot.sound`. The research files are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)

## Attainment at every positive size

For every $n\ge1$, the cyclic group of order $2^n-1$ has a unique multiset-sum family of size $n$. Its labels are the powers of two. For $n\ge2$, two copies of a label can be replaced by the next label, with the last label wrapping to the first. Each carry preserves the weighted sum modulo $2^n-1$ and strictly lowers the positive number of terms.

When no carry is possible, all multiplicities are zero or one. The weighted sum as a natural number lies between one and $2^n-1$. If the sum is zero in the cyclic group, it must therefore be exactly $2^n-1$. This forces every multiplicity to be one. Thus an initial list of exactly $n$ terms could not have had a carry. At $n=1$, the total multiplicity constraint alone gives uniqueness.

Lean checks this formalization of Genkin's Proposition 14 for every positive $n$. It certifies the construction that attains the proposed lower bound. The general lower bound remains open. [Genkin, Proposition 14](https://arxiv.org/pdf/2612.19109v1#page=6)

Run `lean --trust=0 -DwarningAsError=true CyclicBinaryCarry.lean` with the same pinned environment.
