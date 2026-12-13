# Economical covers from fractional pair bounds

**Manuscript · 12 December 2026 · not peer reviewed**

Noga Alon, Béla Bollobás, Jeong Han Kim and Van H. Vu asked for a bound on the number of sets needed to cover all points in a regular linear hypergraph. We give a proof of [their first question in §6, p. 26](https://web.math.princeton.edu/~nalon/PDFS/abkv4.pdf#page=26) of [*Economical covers with geometric applications* (2003)](https://doi.org/10.1112/S0024611502013886). We also give a more general rounding theorem for fractional set covers. All logarithms are natural.

## 1. Results

Write $n$ for the number of points and $\tau$ for the fewest **sets** needed to cover them. In the original problem every set has $k$ points, each point lies in $D$ sets and each pair of distinct points is in at most one set. The last condition is called linearity, or simplicity in the paper. Put
$$
L=\min\{D,\log(2+k/\log D)\},\qquad
M(k,D)=\sup_H k\tau(H)/n.
$$
The supremum is over finite nonempty systems with the specified parameters, allowing $n$ to vary. Counting gives $1\le k\tau/n\le D$.

**Theorem A.** For every pair of integers $D,k\ge2$,
$$
\frac{L}{64}\le M(k,D)\le
\min\{D,\log(2+k/\log D)+e^8+80001\}.
$$
In particular $M(k,D)=\Theta(L)$. ABKV had the order when $k=O(\log D)$ or $k\ge(\log D)^{1+\Omega(1)}$. The difference is visible at $k\sim\log D\,\log\log D$. Their paper already gives substantial lower bounds. The principal issue was the upper bound between the two ranges.

[Order.lean](../lean/Covers/Order.lean) gives both directions as finite inequalities, using a multiplicative constant in the upper bound. [Main.lean](../lean/Covers/Main.lean) gives the displayed additive version. [Lower.lean](../lean/Covers/Lower.lean) constructs a hard instance for each parameter pair. The existence claim does not prescribe $n$. Disjoint unions give arbitrarily large examples. In fact for fixed $D,k$ one can get $L/128$ for every sufficiently large realizable size. Choose the smallest realizable size in each realizable residue class modulo one hard example's size. Fill the remaining vertices with hard copies, which eventually occupy at least half of them.

**Theorem B.** Let a finite family of sets have nonnegative weights $w_A$ of total at most $W>0$. Each point receives at least one unit of weight. Each pair of distinct points receives at most $1/R$ in sets containing both, for integer $R$ with $\log R\ge8$. There are no conditions on set sizes, regularity, or the number of common points in two sets. One can cover all the points using only positive-weight sets at cost
$$
\tau\ \le\ W\left[\log\left(1+\frac{n}{W\log R}\right)+2600\right].
\tag{1}
$$
Here every set costs one to select. The weights form a fractional cover. For any $z\ge0$ the more useful estimate in [SetCover.lean](../lean/Covers/SetCover.lean) is
$$
\tau\ \le\ (z+1000)W+\frac{1600n e^{-z}}{\log R}.
\tag{2}
$$
For example with uniform size $k$, regular degree $D$ and maximum pair count $C$, take $w_A=1/D$, $W=n/k$, and $R=\lfloor D/C\rfloor$ when large enough. Formula (1) then has $\log(1+k/\log R)$. The simple case $C=1$ already gives the desired upper order. The formal proof of Theorem A uses a second route in §4. The constants are deliberately loose. These are asymptotic results.

## 2. The common ingredient

Let a family of $k$-sets on $n$ points have exact fractional degree one at every point and pair weights at most $\delta\le e^{-4k}$. Then at most $100n/k$ positive-weight sets suffice. This is [Sharp.weighted](../lean/Covers/Main.lean). It is enough to handle $k\ge100$, since otherwise one set per point works.

**Schedule.** Start with all points remaining. At stage $0\le i<k$, use
$$
\rho=e^{-i},\qquad r=\min\{k,\lfloor k/(i+1)\rfloor+1\},
\qquad b=k^{-10},\quad \eta=8k^{-7},\quad a=k^{-2}.
$$
Thus $i(r-1)\le k$ and $k\le(i+1)r$. Each original set distributes its weight to every $r$-subset, divided by $\binom{k-1}{r-1}$. The resulting weights $v_A$ have degree one and pair weights at most $\delta$. Indeed the multiplier on a given pair is at most its multiplier on either point. See [Restrict.lean](../lean/Covers/Restrict.lean).

For the current remaining set $T_i$, put
$$
u_A=v_A\rho^{-(r-1)}{\bf 1}_{A\subseteq T_i},\qquad
d_x=\sum_{A\ni x}u_A .
$$
Pair weights are at most $\delta e^{i(r-1)}\le b$.

**Correct the degrees.** For $x\in T_i$ set $f_x=(d_x-1)_+/d_x$, with value zero at $d_x=0$. Replace $u_A$ by $u_A(1-\sum_{x\in A}f_x)_+$. The degree at $x$ is at most $(1-f_x)d_x\le1$. Total weight removed is at most $\sum_x f_xd_x$. Add the missing degree at each remaining vertex as weight on its singleton. Call the result $w'$. Pair weights can only decrease. With $B=\sum_{x\in T_i}|d_x-1|$,
$$
\sum_A w'_A\le |T_i|/r+(r+2)B.
$$
Indeed the retained weight $s$ before adding singletons is at least $(|T_i|-B)/r-B$. The final weight is $|T_i|-(r-1)s$. This is [Clip.lean](../lean/Covers/Clip.lean).

**Sample.** Independently select each set with probability $1-e^{-w'_A}$. Remove its points. Each selected subset, including a singleton, can later be replaced by an original positive-weight set containing it. For $S\subseteq T_i$ of size $s$, the total weight meeting $S$ lies between $s-bs^2$ and $s$ by the first two inclusion-exclusion estimates. It is exactly one for a singleton. The conditional probability that $S$ survives is the exponential of the negative of this weight. Hence at the start of round $i$, for every fixed $S$,
$$
\rho^s\le\Pr(S\subseteq T_i)\le\rho^s e^{ib s^2},\qquad
\Pr(x\in T_i)=\rho .
$$
This induction uses fresh choices conditional on the whole history. It needs no independence between different points. See [Round.lean](../lean/Covers/Round.lean), [Mix.lean](../lean/Covers/Mix.lean) and [Step.lean](../lean/Covers/Step.lean).

**Why little correction is needed.** For $s\le2k$, $e^{ib s^2}\le1+\eta$. At each $x$, $\mathbb E d_x\ge\rho$. Expand the square of the sum for $d_x$. Two $r$-sets through $x$ meeting only at $x$ have union size $2r-1$. For each fixed first set, the total $v$-weight of partners sharing a second point is at most $r\delta$, and such a union has size at least $r$. Thus
$$
\mathbb E d_x^2\le \rho(1+\eta)(1+r\delta\rho^{-(r-1)}).
$$
As $d_x$ is zero off $T_i$,
$$
\mathbb E(d_x-{\bf1}_{x\in T_i})^2\le \rho(2\eta+2kb)\le\rho a^2 .
$$
Cauchy–Schwarz on the survival event gives $\mathbb E B\le n\rho a$. This is the point of keeping the marginal probability exact. See [Variance.lean](../lean/Covers/Variance.lean) and [Numbers.lean](../lean/Covers/Numbers.lean).

The expected cost in round $i$ is at most $n\rho(1/r+2/k)$ since $1-e^{-u}\le u$. Cover final survivors individually. Summing gives at most $10n/k$ for $k\ge100$, since $\sum_{i\ge0}(i+3)2^{-i}=8$ and $k e^{-k}\le1$. Some outcome costs no more than its mean. Replacing subsets by their original sets and dropping repetitions finishes the proof. See [Stages.lean](../lean/Covers/Stages.lean), [Run.lean](../lean/Covers/Run.lean) and [Finish.lean](../lean/Covers/Finish.lean).

**Partial version.** For $2\le r\le\log R/4$, suppose each point has degree at most one and each pair has weight at most $1/R$. We need cover only points of degree one. Take $m=R(r-1)+1$ copies of the system. For each point $x$ distribute its deficit over all $r$-sets of its copies, divided by $\binom{m-1}{r-1}$. Each pair of copies of one point receives at most $(r-1)/(m-1)=1/R$. All degrees are now one. Apply the result above, discard artificial sets and choose a cheapest copy. No full-degree point loses coverage. See [Complete.lean](../lean/Covers/Complete.lean), [Projection.lean](../lean/Covers/Projection.lean) and [Sharp.full_points](../lean/Covers/Pack.lean).

## 3. How arbitrary set sizes fit

First trim every excess degree to one. To reduce a degree $d_x>1$, transfer fraction $1-1/d_x$ of the mass of each set containing $x$ to the same set with $x$ deleted. This changes no other degree, increases no pair weight and preserves total mass, including mass on the empty set. Every new positive set lies in an original positive set. See [Trim.lean](../lean/Covers/Trim.lean). Let $W'$ be the trimmed mass.

If $n\le2W'$ use one set per point. Otherwise $R\le6W'$. Indeed any $s\le R/2$ points have incident weight at least $s-s^2/R\ge s/2$. Take $s=\min(n,\lfloor R/2\rfloor)$.

Select sets independently with probabilities $1-e^{-zw_A}$ using the trimmed weights. The expected number selected is at most $zW'$. The residual set $T$ has expected size $ne^{-z}$. No joint survival bound is necessary at this stage.

Put $r=\lfloor\log R/4\rfloor$. Split every residual trace $A\cap T$ into pieces of size $r$ with at most one smaller piece. Each piece inherits the weight of $A$. Merge coincident pieces by adding weights. Every point of $T$ still has degree one, pair weights have not increased, and the total mass $P$ is at most $W'+|T|/r$ by summing $1+|A\cap T|/r$ against the weights. This is [Cut.lean](../lean/Covers/Cut.lean).

**Keep the last piece.** Give each of $r$ pools $m=R+\lceil P\rceil$ new points. Extend a piece of size $s$ by one uniformly chosen point from each of the first $r-s$ pools, independently. Use the entire distribution as fractional weights. Every original point keeps its degree. A new point has degree at most $P/m\le1$. An original and a new point receive at most $1/m$ together. Two new points receive at most $P/m^2$ if in different pools and zero otherwise. All pair weights are therefore at most $1/R$. This is [Pad.lean](../lean/Covers/Pad.lean).

The partial version covers all real points of $T$ with at most $100(|T|/r+m)$ sets. Since $R\le6W'$ and $R\ge2$, we have $m\le10W'+|T|/r$. Project everything back to the original sets. The residual bill is at most
$$
1000W'+200|T|/r.
$$
Use $r\ge\log R/8$ and average the two bills to get (2). Choosing $z=\log(1+n/(W\log R))$ gives (1). See [Pack.lean](../lean/Covers/Pack.lean) and [SetCover.lean](../lean/Covers/SetCover.lean).

## 4. A second upper proof for the original problem

This proof retains a useful nonlinear dependence on $D$. When $\log D\ge8$ let $r=\lfloor\log D/4\rfloor$. Choose each edge independently with probability $1-t$. Within each trace on the remaining set $T$ of size greater than $r$, put the points in cyclic order and take every consecutive window of length $r$. Ignore shorter traces. Each point on a long trace belongs to exactly $r$ windows. Linearity gives pair count at most $r$. Give every window weight $1/(Dr)$. Points incident only to long traces have degree one. Cover them by the partial result for at most $100|T|/r$ sets.

For an edge $e$, count the vertices in it missed by all selected edges other than $e$. The other incident edge sets are disjoint by linearity. This count $X_e$ has law $\mathrm{Bin}(k,t^{D-1})$. Add every $e$ with $X_e\le r$. These repairs cover every remaining point on a short trace. The probability of a repair is at most $2^r \mathbb E 2^{-X_e}=2^r(1-t^{D-1}/2)^k$. Thus the normalized cost is at most
$$
D(1-t)+Dr2^r(1-t^{D-1}/2)^k+100kt^D/r.
$$
We included the extra factor $r$ used in the formal bound. For $x=k/\log D\ge100$, choose $t=(100/x)^{1/D}$. The middle term is at most $Dr2^rD^{-50}\le1$. The last is at most $80000$. The first is at most $\log x$. If $x<100$ and $k\ge3$, use the windows directly with length $\min(r,k-1)$, so the normalized cost is at most $80000$. For $k=2$ use one set per point. For $\log D<8$ use all edges. Every cover costs at most all edges. This proves the stated upper bound. See [Economical.lean](../lean/Covers/Economical.lean), [Rate.lean](../lean/Covers/Rate.lean), [AllRanks.lean](../lean/Covers/AllRanks.lean) and [Main.lean](../lean/Covers/Main.lean).

## 5. A lower bound that always preserves linearity

Take the grid $[2D]^k$ with $N=(2D)^k$ points and $M=Nk/(2D)$ axis lines. Independently split each line into two labelled halves uniformly. Make the halves vertices of a new hypergraph, one edge per grid point containing the half it belongs to in each direction. This is $D$-regular and $k$-uniform. Two halves on different lines meet at most once. A cover must select grid points meeting the first half of every line.

Fix an integer $a\ge1$ with $2a\le D$. For any candidate $J$ of size at most $aN/(4D)$, the average line occupancy is at most $a/2$. At least half the lines contain at most $a$ selected points. On each such line the first half misses $J$ with probability at least
$$
\frac{\binom{2D-a}{D}}{\binom{2D}{D}}\ge4^{-a}.
$$
Each of the $a$ successive exclusions costs a factor at most four. Independence over lines bounds success by $\exp(-M4^{-a}/2)$. There are at most
$$
D^{aN/(4D)}(1+1/D)^N\le\exp((1+a\log D/4)N/D)
$$
candidates, by summing $D^{-|J|}$ over all subsets. The product is less than one if $(4+a\log D)4^a<k$. Then some outcome forces normalized cost at least $a/4$, since the new system has $2M=Nk/D$ vertices.

For $L\ge16$ take $a=\lfloor L/8\rfloor$. We have $16a\ge L$, $8a\le D$, and $\log D\ge2$. The required strict inequality follows from $4a4^a+2<e^{8a}\le 2+k/\log D$. For $L<16$ the counting lower bound suffices on the ordinary grid $[k]^D$. See [Grid.lean](../lean/Covers/Grid.lean), [SplitGrid.lean](../lean/Covers/SplitGrid.lean), [Avoid.lean](../lean/Covers/Avoid.lean), [CountSets.lean](../lean/Covers/CountSets.lean), [Light.lean](../lean/Covers/Light.lean), [LowerRate.lean](../lean/Covers/LowerRate.lean) and [Lower.lean](../lean/Covers/Lower.lean).

## 6. Perspective and limits

ABKV already use thinning, completion and projection. [Kahn](https://onlinelibrary.wiley.com/doi/abs/10.1002/%28SICI%291098-2418%28199603%298%3A2%3C149%3A%3AAID-RSA5%3E3.0.CO%3B2-Y) studies fractional pair loads for matchings. [Ford, Green, Konyagin, Maynard and Tao, Theorem 3](https://arxiv.org/pdf/1412.5029#page=12) track joint survival in a multistage covering argument. [Henning and Yeo, Theorem 21](https://findresearcher.sdu.dk/ws/portalfiles/portal/263877160/jgt.23051.pdf) use random partitions for transversals. Here the independent partitions are placed inside different grid lines. The combination of degree correction, decreasing ranks, and retaining short pieces gives the general fractional theorem.

Applications to linear transversals, total domination and identifying codes, and sharper lower and upper estimates near logarithmic rank, are not part of this repository; the sharper estimates remain paper arguments. The second ABKV question is unresolved. No priority claim follows from formal verification.
