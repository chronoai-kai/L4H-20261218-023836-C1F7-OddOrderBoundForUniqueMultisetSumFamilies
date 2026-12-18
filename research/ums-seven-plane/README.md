# Unique multiset sums over the plane of order seven

A family with unique multiset sums has distinct entries. Repeated entries would let us replace one occurrence by an additional occurrence of the other. The property also passes to subfamilies, since a conflicting multiplicity vector can be extended by ones.

For six distinct points in the plane over the field of seven elements, there are two cases.

- If the points lie on a line, translate that line so its omitted point is zero. The six remaining points sum to zero. Repeating one nonzero point and its negative three times each gives a second multiplicity vector of weight six with sum zero. Lean checks the six-entry model on the residue line.
- Otherwise pick three affinely independent points. An invertible affine map sends them to (0,0), (1,0), and (0,1). Order the other three using the encoding 7x+y on least representatives. This leaves exactly C(46,3) = 15,180 triples. Lean checks a collision with a nonconstant weight-six vector for each such triple. The certificate uses 115 multiplicity patterns.

It follows that every UMS family in this plane has at most five entries. Its group order is 49, which exceeds the conjectured bound 2^5−1 = 31 at five entries. The affine reduction above is a written argument. The Lean files check the normalized cases, the line model, and invariance under affine isomorphisms and relabeling. The general odd-order conjecture remains open. [Frozen target](https://github.com/lean4human/L4H-20261218-023836-C1F7-OddOrderBoundForUniqueMultisetSumFamilies/blob/251b4fb19b1c5f2b82a501a8e5cca44a9b75801e/lean/targets/proposition/Target.lean) · [Genkin, Conjecture 22](https://arxiv.org/html/2612.19109v1#S9)

With the topic's dependencies built, run from the repository root.

~~~sh
topic_root="$PWD"
proof_dir="$topic_root/research/ums-seven-plane"
cd "$topic_root/lean/environment"
lake env sh -c 'export LEAN_PATH="$2:$LEAN_PATH"
  lean --trust=0 --root="$1" -o "$2/Target.olean" "$1/lean/targets/proposition/Target.lean" &&
  lean --trust=0 --root="$2" -o "$2/F7Computation.olean" "$2/F7Computation.lean" &&
  lean --trust=0 --root="$2" -o "$2/F7Normalized.olean" "$2/F7Normalized.lean" &&
  lean --trust=0 --root="$2" "$2/F7Transport.lean"' sh "$topic_root" "$proof_dir"
~~~

Lean 4.35.0 reports propext, Classical.choice and Quot.sound. Original contributions are licensed CC BY 4.0.

From the research directory, run `python3 check-f7.py` to enumerate normalized families with five and six entries. The replay found 54 five-entry UMS families among 1,035 candidates and zero six-entry UMS families among 15,180 candidates. Run `python3 build-f7-cover.py` there to regenerate the 115 multiplicity patterns for six entries.
