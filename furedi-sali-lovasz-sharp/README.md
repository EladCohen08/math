# Lovász's bound is asymptotically sharp for 3-critical hypergraphs

**Status: fully Lean-verified.** The limit, its construction and Lovász's upper bound are all checked by Lean 4 with Mathlib. Nothing is assumed beyond Lean's three standard axioms.

**Source question.** Z. Füredi and A. Sali, *Some new bounds on partition critical hypergraphs*, European J. Combin. **33** (2012) 844–852, [doi:10.1016/j.ejc.2011.09.023](https://doi.org/10.1016/j.ejc.2011.09.023). Problem 2 and the remark after Theorem 5 (p. 845): their method cannot decide whether $\limsup_n t_r(n)/\binom{n}{r-1}$ is below $1$.

## Statement

An $r$-uniform hypergraph is *3-critical* if it has no proper 2-colouring (one with no monochromatic edge) but every proper subhypergraph has one. Let $t_r(n)$ be the largest number of edges of a 3-critical $r$-uniform hypergraph on exactly $n$ vertices ($0$ if none exists). Lovász proved $t_r(n)\le\binom{n}{r-1}$.

**Theorem.** For every fixed $r\ge3$,

$$\lim_{n\to\infty}\frac{t_r(n)}{\binom{n}{r-1}}=1 .$$

In particular the limsup asked about by Füredi and Sali equals $1$. The exact finite value of $t_r(n)$ is not determined here.

## Where it is in Lean

All in namespace `Toft`, project [`lean/`](lean).

| Lean name | File | What it says |
|---|---|---|
| `Graph V`, `Proper`, `Uniform`, `Critical` | [Parity/Toft.lean:5](lean/Parity/Toft.lean#L5) | A hypergraph is a `Finset (Finset V)` (no repeated edges). `Critical r E`: `r`-uniform, no isolated vertex, no proper 2-colouring, and deleting any edge makes it 2-colourable. |
| `ThreeCritical`, `critical_iff` | [Parity/ToftExact.lean:9](lean/Parity/ToftExact.lean#L9) | The textbook definition (every proper subhypergraph, removing vertices or edges, is 2-colourable) and its equivalence with `Critical`. |
| `maximum n r` | [Parity/ToftCounts.lean:15](lean/Parity/ToftCounts.lean#L15) | $t_r(n)$: the `sSup` of edge counts over critical hypergraphs on exactly `n` vertices, with `0` for an empty class; `maximum_spec` ([ToftResult.lean:9](lean/Parity/ToftResult.lean#L9)) pins it down. |
| `lovasz` | [Parity/Lovasz.lean:108](lean/Parity/Lovasz.lean#L108) | Lovász's bound `E.card ≤ (card V).choose (r-1)`, proved here. |
| **`toft_limit`** | [Parity/ToftResult.lean:31](lean/Parity/ToftResult.lean#L31) | For `3 ≤ r`: `Tendsto (fun n => maximum n r / n.choose (r-1)) atTop (𝓝 1)`. |
| **`furedi_sali`** | [Parity/ToftResult.lean:38](lean/Parity/ToftResult.lean#L38) | For `3 ≤ r`: `limsup (fun n => maximum n r / n.choose (r-1)) atTop = 1`. |
| `near_lovasz` | [Parity/ToftResult.lean:43](lean/Parity/ToftResult.lean#L43) | The same without `maximum`: for every real `a < 1`, eventually there is an actual 3-critical `r`-graph on `n` vertices with more than `a·C(n, r−1)` edges. |

## Assumptions and axiom audit

Nothing beyond Mathlib and Lean's standard axioms. No `sorry`, no `native_decide`, no new `axiom`. [`lean/Audit.lean`](lean/Audit.lean) prints:

```
'Toft.furedi_sali' depends on axioms: [propext, Classical.choice, Quot.sound]
'Toft.toft_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Toft.near_lovasz' depends on axioms: [propext, Classical.choice, Quot.sound]
'Toft.maximum_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Toft.critical_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Toft.lovasz' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Paper

[`paper/Critical-hypergraphs.pdf`](paper/Critical-hypergraphs.pdf) (four pages; LaTeX source [`paper/Critical-hypergraphs.tex`](paper/Critical-hypergraphs.tex)). Idea: keep almost all of a star (every $r$-set through one centre), so each star edge has a private colouring making it the only monochromatic edge, then add marker gadgets, laid out on grids, that rule out the colourings satisfying the star while preserving those private colourings. All star edges then survive passing to a minimal (critical) subfamily, and the gadgets cost a vanishing fraction of the vertices.

## Re-check

```sh
cd lean && lake exe cache get && lake build && ../../scripts/audit.sh .
```

Lean `v4.36.0`, Mathlib `v4.36.0` (exact commit in [`lake-manifest.json`](lean/lake-manifest.json)). The `Parity.*` modules are the subset of a larger project that this theorem imports; some carry their own `#print axioms` lines, which `lake build` prints.
