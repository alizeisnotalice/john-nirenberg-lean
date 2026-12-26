# A dimension-free John–Nirenberg inequality for cubes

**Yibo Peng · Haotian Tang · Zhihao Zheng**

[![Lean verification](https://github.com/alizeisnotalice/john-nirenberg-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/alizeisnotalice/john-nirenberg-lean/actions/workflows/verify.yml)

[Project website](https://alizeisnotalice.github.io/john-nirenberg-lean/) ·
[Blueprint](https://alizeisnotalice.github.io/john-nirenberg-lean/blueprint/) ·
[Proof graph](https://alizeisnotalice.github.io/john-nirenberg-lean/blueprint/dep_graph_document.html) ·
[PDF guide](https://alizeisnotalice.github.io/john-nirenberg-lean/blueprint.pdf) ·
[Lean declarations](https://alizeisnotalice.github.io/john-nirenberg-lean/docs/)

This repository gives a Lean 4 proof of the finite-cube formulation of
[Michael Cwikel’s Question J-N, p. 2](https://arxiv.org/pdf/1702.00602#page=2).
The same two constants work in every positive dimension.

## Complete v2 numbered-result supplement

The article [*A three-level proof of the dimension-free John–Nirenberg
inequality for cubes*](https://hexagonmath.org/2612.05986v2) contains fifteen
numbered statements (fourteen theorem/proposition/lemma statements and one grid-testing remark). The supplement PaperV2
keeps the original pinned proof of Theorem 1.1 and verifies every numbered
conclusion at its actual scope:

* arbitrary finite families of distinct dyadic parents, with no first-crossing
  restriction and with independently chosen child selections;
* the same exponential rate from testing only dyadic cubes and their ternary
  descendants;
* the weighted variance lemma on arbitrary finite products of probability
  spaces, for actual square-integrable real functions (not only finite laws);
* literal scalar inequalities, exact level coefficients, jump accounting and
  strict error bounds.

The independent all-subcube statement is unchanged. See [the v2 result map](RESULT_MAP.md),
[reproduction instructions](REPRODUCE.md), and [public prior scope](PRIOR_SCOPE.md).
**Independent source-only replay:** PASS (2026-12-26), all 129 local
Lean modules and 26 direct theorem-level axiom checks, using the exact
Lean/Mathlib pins and an initially empty project output directory.
[Full replay evidence](verification/independent-source-replay-20261226.log).

Neither a priority claim nor a solution to the separate general
John–Strömberg-pair problem is made.

## Theorem

Let $Q$ be an axis-parallel cube of finite positive side length in $\mathbb R^d$,
$d\ge 1$. For a real function $f\in L^1(Q)$, put

$$
f_R=\frac{1}{|R|}\int_R f,\qquad
B_Q(f)=\sup_{R\subseteq Q}\frac{1}{|R|}\int_R |f-f_R|.
$$

The supremum ranges over **all** axis-parallel subcubes of positive side length,
including $Q$. For $0<B_Q(f)<\infty$ and every $t>0$, the proof gives

$$
\frac{\bigl|\{x\in Q : |f(x)-f_Q|>t\}\bigr|}{|Q|}
\le 2^{1-t/(2^{20}B_Q(f))}
=2\exp\!\left(-\frac{\log 2}{2^{20}}\frac{t}{B_Q(f)}\right).
$$

The proof establishes existence with explicit constants. It makes no claim
of optimality or of a general John–Strömberg pair condition.

## Inspect the statement

[Challenge.lean](JohnNirenbergStatement/Challenge.lean) uses only Mathlib.
It defines a cube directly as a product of intervals, writes each average as an
integral divided by the volume, and takes the supremum over centers and positive
radii. [Solution.lean](JohnNirenbergStatement/Solution.lean) proves that these
definitions agree with the proof library. In particular, `seminorm_eq` proves
both directions of the supremum comparison.

| What to check | Lean declaration |
|---|---|
| Exact constants in the interval formulation | [`JohnNirenbergStatement.explicit_bound`](JohnNirenbergStatement/Solution.lean#L40) |
| Constants chosen before the dimension | [`JohnNirenbergStatement.answer`](JohnNirenbergStatement/Solution.lean#L49) |
| Base-two inequality | [`JohnNirenberg.dimensionFree`](JohnNirenberg.lean#L16) |
| Natural exponential form | [`JohnNirenberg.johnNirenberg`](JohnNirenberg.lean#L33) |

## Build and verify

With [Elan](https://github.com/leanprover/elan) installed, run

```sh
git clone https://github.com/alizeisnotalice/john-nirenberg-lean.git
cd john-nirenberg-lean
lake exe cache get
lake build
lake env lean Checks/Progress.lean
lake env leanchecker --fresh JohnNirenbergStatement.Solution
```

The project pins Lean 4.36.0 and [Mathlib](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
The default build checks the statements and guards the transitive axiom lists
against changes. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`.
The final command replays the solution and its imports in an empty Lean kernel
environment. No Python or TeX installation is needed for the Lean proof.

## Reading the proof

1. [Normalization](JohnNirenberg/Cubes.lean) and [dyadic differentiation](JohnNirenberg/Differentiation.lean)
   pass from the original function to first crossings of cube means.
2. A [Boolean projection bound](JohnNirenberg/BooleanMoment.lean) controls the
   [retained mass](JohnNirenberg/Mass.lean) at three density cutoffs. One finite
   ternary depth works for all selections in a fixed dimension.
3. [Parent energy](JohnNirenberg/ParentEnergy.lean) and [testing](JohnNirenberg/ParentBounds.lean)
   use the same centered function at all three levels. A [finite variance argument](blueprint/tensor.md)
   sums the functions over an arbitrary [finite stopping tree](JohnNirenberg/TreeEstimate.lean).
4. [Packing](JohnNirenberg/Packing.lean) gives the [first-passage recurrence](JohnNirenberg/FirstCrossing.lean).
   Its [scalar contraction](JohnNirenberg/Constants.lean) yields the exponent $2^{-20}$ in base two.

The [finite witnesses](JohnNirenberg/Rows/) cover 352 closed intervals and
45 grid steps. Lean checks their integer power comparisons with `decide +kernel`.
The two [generators](Tools/) are provided for reproducibility.

See the [blueprint build instructions](blueprint/README.md) to generate the
interactive graph and the source index locally. The organization follows
[Terence Tao’s PFR project](https://github.com/teorth/pfr).

## Attribution

The proof and its Lean formalization were developed with assistance from
OpenAI Codex. For citation details see [CITATION.cff](CITATION.cff).
The [formalization record](formalization.yaml) lists the exact scope and entry points.
