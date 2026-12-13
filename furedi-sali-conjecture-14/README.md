# Füredi–Sali Conjecture 14 is false

**Status: fully Lean-verified.** The whole proof, upper bound and construction, is checked by Lean 4 with Mathlib. Nothing is assumed beyond Lean's three standard axioms.

**Source question.** Z. Füredi and A. Sali, *Some new bounds on partition critical hypergraphs*, European J. Combin. **33** (2012) 844–852, [doi:10.1016/j.ejc.2011.09.023](https://doi.org/10.1016/j.ejc.2011.09.023). Definition 6 (p. 846), Theorem 7 (upper bound), Conjecture 14 (p. 851).

## Statement

A family $E_1,\dots,E_t$ of distinct $k$-subsets of $[n]$, each with a prescribed bipartition $\{A_i, E_i\setminus A_i\}$, is *partition-critical* if for every $i$ some bipartition $\{C_i, [n]\setminus C_i\}$ of $[n]$ cuts $E_i$ as prescribed but cuts no earlier $E_j$ ($j<i$) as prescribed. Let $p_k(n)$ be the largest such $t$. Füredi and Sali proved

$$p_k(n)\ \le\ f(n,k)=\sum_{i=0}^{k-1}\binom{n-1}{i}$$

and conjectured (Conjecture 14) that for fixed $k$ the gap $f(n,k)-p_k(n)$ is $\Omega(n^{k-4})$.

**Theorem.** For every $k\ge1$ and every $n\ge 2^{k-1}+k-1$,

$$p_k(n)=\sum_{i=0}^{k-1}\binom{n-1}{i}.$$

So the gap is eventually $0$ for every fixed $k\ge4$, and Conjecture 14 fails. Moreover, for $k=4$ and $k=5$ the value is known at every $n\ge1$:

$$p_k(n)=\min\Big\{\binom nk,\ \sum_{i=0}^{k-1}\binom{n-1}{i}\Big\}.$$

## Where it is in Lean

All in namespace `PartitionPath`, project [`lean/`](lean).

| Lean name | File | What it says |
|---|---|---|
| `Prescribed n k t` | [Parity/PathExact.lean:10](lean/Parity/PathExact.lean#L10) | Definition 6 with $t$ edges: `E A C : Fin t → Finset ℕ`, `E` injective (simple), each `E i ⊆ range n` of size `k`, `C i ∩ E i = A i`, and for `j < i` neither `C i` nor its complement cuts `E j` as `A j`. |
| **`exact_maximum`** | [Parity/PathExact.lean:87](lean/Parity/PathExact.lean#L87) | For `1 ≤ k` and `2^(k-1) + (k-1) ≤ n`: `IsGreatest {t | Prescribed n k t} (∑ d ∈ range k, (n-1).choose d)`. The value is attained and nothing larger is feasible. |
| **`conjecture14_false`** | [Parity/PathExact.lean:99](lean/Parity/PathExact.lean#L99) | For `4 ≤ k`: `¬ ∃ c > 0, ∃ N, ∀ n ≥ N, c·n^(k-4) ≤ bound n k − maximum n k`. |
| `value` | [Parity/PathExact.lean:95](lean/Parity/PathExact.lean#L95) | `maximum n k = bound n k`, where `maximum` is the `sSup` of feasible sizes and `bound` is $f(n,k)$ ([PathLayers.lean:83](lean/Parity/PathLayers.lean#L83)). |
| `four_all`, `four_value` | [Parity/PathFour.lean:91](lean/Parity/PathFour.lean#L91) | Exact value for $k=4$, every $n$. |
| `five_all`, `five_value` | [Parity/PathFive.lean:214](lean/Parity/PathFive.lean#L214) | Exact value for $k=5$, every $n$. |

Why the definition is faithful: the paper's partitions are unordered, so fixing the orientation $A_i=C_i\cap E_i$ loses nothing; either side may be empty, as in the paper; injectivity of `E` is the paper's requirement that $E$ is a set of $k$-sets. The upper bound (`upper`, [PathBound.lean](lean/Parity/PathBound.lean)) is proved in Lean, not assumed. Indices are zero-based.

The general theorem uses no computed certificates. The $k=4,5$ small cases use finite witness lists checked by ordinary kernel reduction (`decide`, no `native_decide`).

## Assumptions and axiom audit

Nothing beyond Mathlib and Lean's standard axioms. No `sorry`, no `native_decide`, no new `axiom`. [`lean/Audit.lean`](lean/Audit.lean) prints:

```
'PartitionPath.exact_maximum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PartitionPath.value' depends on axioms: [propext, Classical.choice, Quot.sound]
'PartitionPath.conjecture14_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'PartitionPath.four_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'PartitionPath.four_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'PartitionPath.five_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'PartitionPath.five_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'PartitionPath.prescribed_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'PartitionPath.attain' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Paper

[`paper/Sharpness.pdf`](paper/Sharpness.pdf) (six pages; LaTeX source [`paper/Sharpness.tex`](paper/Sharpness.tex)). Idea: order the vertices on a line and group rows by the number of colour changes; a witness with fewer changes can never match an earlier pattern with more, so layers listed in decreasing order never conflict. Edges are kept distinct by a labels-mod-$2^m$ packing.

## Re-check

```sh
cd lean && lake exe cache get && lake build && ../../scripts/audit.sh .
```

Lean `v4.36.0`, Mathlib `v4.36.0` (exact commit in [`lake-manifest.json`](lean/lake-manifest.json)).
