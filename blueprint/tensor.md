# The finite proof of the tensor estimate

The declaration `JohnNirenberg.Three.tensorEstimate` in
[TreeEstimate](../JohnNirenberg/TreeEstimate.lean) proves the instance of (20)
used by the three-level argument. The dyadic stopping depth and the common
ternary observation depth are arbitrary natural numbers. The proof works with
conditional variances on finite products. It gives the constants
$K=7+\sqrt 2$ and $\eta=5/128$.

## Coordinates

At ternary depth $n$, put $N=3^n$. Each coordinate has a uniform label in
$\{0,\ldots,N-1\}$. At a dyadic child indexed by a bit vector $v$, the parent
label in coordinate $i$ is $\lfloor(N v_i + a_i)/2\rfloor$ when the child
label is $a_i$. The convention at interior ternary boundaries makes
`label_half` pointwise on an open child. `descend_avg` and `descend_variance`
give the mean and variance identities under this map.

A row records an ancestor function in current coordinates, its centers and
scale, and its jumps in each coordinate. For a center $c$ and radius $r$
the jumps are at $p=c\pm r3^{-j-1}$ for $0\le j<n$. Their amplitudes $J$
depend only on the other coordinates. All cuts are multiples of $1/N$.
The identity for differences of row values is preserved under restriction
because $p$ becomes $2p-v_i$. At insertion the expansion follows by induction
on the path length. An outer digit fixes the corresponding sign, so the
sum of consecutive slice differences telescopes. A middle digit shortens
the path. See `expansion`, `root_diff` and `root_budget`.

## From one row to a family

For independent coordinates, write $V_i(F)$ for the expected variance
obtained by resampling coordinate $i$. The lemma `variance_sum` proves
\[
 \operatorname{Var}\Big(\sum_j F_j\Big)
 \le K\sum_j\Big(\operatorname{Var}(F_j)+\sum_i(w_{ji}-1)V_i(F_j)\Big)
\]
when each weight is at least one and $\sum_j1/w_{ji}\le K$ for each $i$.
It averages one coordinate at a time, applying weighted Cauchy–Schwarz
to the increments. Averaging another coordinate cannot increase $V_i$.

In one coordinate the weight is reset to one if the new center lies in
$(-8,9)$ and is multiplied by $\sqrt2$ otherwise. There are at most five
nearby strict ancestors. The bound follows by counting centers at distances
below $1,2,4,8$ from the interval. The distances at least double at each
restriction. The identity
$1+K/\sqrt2+5(1-1/\sqrt2)=K$ gives the reciprocal bound including a
newly inserted row. See `Sparse.child` and `Ready.child`.

## Summation across depths

For $0<p<1$, write $V(p)=p(1-p)$ and $t(p)=\min(p,1-p)$.
Charge a jump the quantity $B\,\mathbb E J^2$ with
\[
 B=\begin{cases}
 \eta |p-c| & -8<c<9,\\
 (w(2\sqrt2-2)-1)V(p)+w(2-\sqrt2)/3 & \text{otherwise}.
 \end{cases}
\]
A jump outside the open interval has zero charge, including at endpoints.
The far case has at most one interior jump, by the ratio of consecutive
distances. Its coordinate variance is $V(p)\mathbb E J^2$. The coordinate
variance of the child means is at most $t(p)^2\mathbb E J^2$.
The lemmas `credit_terminal` and `credit_step` show that the charge covers
the weighted excess at a leaf, or the excess for child means together
with the expected remaining charge. The new charge at insertion is
$\eta$ times the jump energy. See `Row.cost_step` and `root_cost`.

The induction `tree_estimate` bounds the integral of the squared sum of
the strict ancestors and remaining tree by the current volume times
`Rows.score`, plus $K$ times the remaining tree cost. The score is the
square of the sum of row means plus $K$ times the sum of their variances
and charges. A new centered row leaves the sum of means unchanged.
`Rows.step` bounds the average child score and `Rows.terminal` handles
stopped nodes. At the root the ancestor family is empty and has zero score.
The result is `Tensor.haar` on the original Lebesgue cube.
