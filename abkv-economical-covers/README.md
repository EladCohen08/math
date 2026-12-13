# The order of economical covers of regular linear hypergraphs

**Status: fully Lean-verified.** Both directions are checked by Lean 4 with Mathlib, unconditionally: no earlier covering theorem is taken as a hypothesis, and nothing is assumed beyond Lean's three standard axioms.

**Source question.** N. Alon, B. Bollobás, J. H. Kim and V. H. Vu, *Economical covers with geometric applications*, Proc. London Math. Soc. **86** (2003) 273–301, [doi:10.1112/S0024611502013886](https://doi.org/10.1112/S0024611502013886). §6, first question ([preprint p. 26](https://web.math.princeton.edu/~nalon/PDFS/abkv4.pdf#page=26)).

## Statement

Let $H$ be a finite, nonempty, $D$-regular, $k$-uniform, simple (linear: two vertices lie in at most one common edge) hypergraph on $n$ vertices, and let $\tau(H)$ be the fewest edges covering all vertices. Always $n/k\le\tau(H)\le n$. ABKV asked for the worst case of $k\tau(H)/n$; they had its order when $k=O(\log D)$ or $k\ge(\log D)^{1+\Omega(1)}$.

**Theorem.** For all integers $D,k\ge2$, with $L=\min\{D,\ \log(2+k/\log D)\}$ (natural log),

$$\sup_H\frac{k\,\tau(H)}{n}=\Theta(L).$$

Explicitly: every such $H$ has a cover with $k\tau\le(1+2(e^8+80001))\,L\,n$, and for every $D,k\ge2$ some such $H$ has $k\tau\ge L\,n/64$ for every cover. The constants are large; the result is about the order.

A by-product, also verified: a rounding theorem for arbitrary fractional set covers whose pair loads are at most $1/R$ (`fractional_cover`, Theorem B in the paper).

## Where it is in Lean

Namespaces `Sharp` and `Cover`, project [`lean/`](lean).

| Lean name | File | What it says |
|---|---|---|
| `Cover.Linear H D k` | [Covers/Core.lean:18](lean/Covers/Core.lean#L18) | Every edge has `k` vertices, every vertex lies in `D` edges, two distinct vertices share at most one edge. |
| `Cover.Covers H J` | [Covers/Core.lean:23](lean/Covers/Core.lean#L23) | Every vertex is in some edge of `J`. |
| `Cover.Instance D k` | [Covers/Grid.lean:16](lean/Covers/Grid.lean#L16) | A finite nonempty vertex type with a `Linear` edge map. |
| `Sharp.scale D k` | [Covers/Order.lean:12](lean/Covers/Order.lean#L12) | $L=\min\{D,\log(2+k/\log D)\}$. |
| **`Sharp.order_of_covers`** | [Covers/Order.lean:14](lean/Covers/Order.lean#L14) | For `2 ≤ D`, `2 ≤ k`: (i) every instance `G` has a cover `J` with `k·|J| ≤ |V|·((1 + 2(e^8 + 80001))·scale D k)`; (ii) some instance has `scale D k · |V| ≤ 64·(k·|J|)` for every cover `J`. |
| `Sharp.economical_cover` | [Covers/Main.lean:55](lean/Covers/Main.lean#L55) | Upper bound in additive form: `k·|J| ≤ |V|·min(D, log(2 + k/log D) + e^8 + 80001)`. |
| `Sharp.lower_bound` | [Covers/Lower.lean:105](lean/Covers/Lower.lean#L105) | The hard instance for each `D, k`. |
| `Sharp.fractional_cover` | [Covers/SetCover.lean:91](lean/Covers/SetCover.lean#L91) | Theorem B: rounding an arbitrary fractional cover with small pair loads. |

## Assumptions and axiom audit

Nothing beyond Mathlib and Lean's standard axioms. No `sorry`, no `native_decide`, no new `axiom`. [`lean/Audit.lean`](lean/Audit.lean) prints:

```
'Sharp.order_of_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharp.economical_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharp.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharp.fractional_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharp.set_cover_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Paper

[`paper/Economical-covers.pdf`](paper/Economical-covers.pdf) (five pages; Markdown source [`paper/proof.md`](paper/proof.md), which links each step to its Lean file). Upper bound: thin the edges at random, cut each surviving trace into short cyclic windows, give the windows fractional weight, and round with a multistage argument that only needs small pair loads; repair the few bad edges. Lower bound: split every line of the grid $[2D]^k$ into two random halves and take the halves as vertices, which keeps the system $D$-regular, $k$-uniform and linear while forcing large covers.

## Re-check

```sh
cd lean && lake exe cache get && lake build && ../../scripts/audit.sh .
```

Lean `v4.36.0`, Mathlib `v4.36.0` (exact commit in [`lake-manifest.json`](lean/lake-manifest.json)). Module files were renamed into `Covers/` from a flat layout; only `import` lines changed.
