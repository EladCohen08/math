# Lean-verified results

Answers to three published open questions in extremal and probabilistic combinatorics. **Every proof here is checked end to end by Lean 4 with Mathlib**: no `sorry`, no `native_decide`, no extra axioms. Results whose proofs are only on paper are not in this repository.

| Result | Question it answers | Status | Main Lean theorem |
|---|---|---|---|
| [**Füredi–Sali Conjecture 14 is false**](furedi-sali-conjecture-14): for fixed $k\ge4$ and $n\ge2^{k-1}+k-1$, the largest partition-critical $k$-graph has exactly $\sum_{i<k}\binom{n-1}{i}$ edges (their upper bound); exact for every $n$ when $k=4,5$ | Füredi & Sali, *Some new bounds on partition critical hypergraphs*, European J. Combin. 33 (2012) 844–852, Conjecture 14 | Fully Lean-verified | [`PartitionPath.exact_maximum`](furedi-sali-conjecture-14/lean/Parity/PathExact.lean#L87), [`PartitionPath.conjecture14_false`](furedi-sali-conjecture-14/lean/Parity/PathExact.lean#L99) |
| [**Lovász's bound is asymptotically sharp**](furedi-sali-lovasz-sharp): $t_r(n)/\binom{n}{r-1}\to1$ for 3-critical $r$-uniform hypergraphs, every fixed $r\ge3$ | Same paper, Problem 2 and the remark after Theorem 5 (is the limsup below 1?) | Fully Lean-verified | [`Toft.furedi_sali`](furedi-sali-lovasz-sharp/lean/Parity/ToftResult.lean#L38) |
| [**Order of economical covers**](abkv-economical-covers): worst-case cover size of simple $D$-regular $k$-uniform hypergraphs is $\Theta\big(\tfrac nk\min\{D,\log(2+k/\log D)\}\big)$ | Alon, Bollobás, Kim & Vu, *Economical covers with geometric applications*, Proc. LMS 86 (2003) 273–301, §6, first question | Fully Lean-verified | [`Sharp.order_of_covers`](abkv-economical-covers/lean/Covers/Order.lean#L14) |

Each folder has a README (statement in words and LaTeX, the Lean definitions and what each main theorem says, the axiom audit), `paper/` (PDF and source) and `lean/` (a Lake project pinned to Lean and Mathlib `v4.36.0`).

## How to check

With [elan](https://github.com/leanprover/elan) installed, for any result folder:

```sh
cd furedi-sali-conjecture-14/lean && lake exe cache get && lake build && ../../scripts/audit.sh .
```

[`scripts/audit.sh`](scripts/audit.sh) rejects `sorry`, `admit`, `native_decide` or any `axiom` in the sources, then runs `#print axioms` on every main theorem (listed in each project's `Audit.lean`) and fails unless each depends only on `propext`, `Classical.choice` and `Quot.sound`. [CI](.github/workflows/lean.yml) runs the same build and audit for all three projects on every push.

## Status and provenance

- The mathematics and the Lean proofs were produced by AI agents (GPT models), with Elad Cohen directing the work. **No human expert has reviewed them yet.**
- Lean verification means the formal statements are proved. Whether each formal statement matches the published question is explained in each folder's README; an independent reviewer read the definitions against the source papers and found them faithful.
- **Priority is unconfirmed.** Literature searches found no earlier solution, but they cannot rule one out; the authors of the source papers have not been contacted.

## Licence

Lean code and scripts: [Apache-2.0](LICENSE). Papers (`*/paper/`): [CC BY 4.0](LICENSE-CC-BY-4.0).
