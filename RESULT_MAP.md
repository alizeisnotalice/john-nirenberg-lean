# Hexagon 2612.05986v2 exact statement roster

Public article *A three-level proof of the dimension-free John–Nirenberg inequality for cubes*, DOI-free record https://hexagonmath.org/2612.05986v2. Public PDF SHA256 388936a1b25fe5ec6111ca46ede513d9fc179274921958d3c799604fe0147864. Public source archive SHA256 eb21f51bf232ef95272fd08e2824a427903f3af25cc98ff16d4f8903476085f5. Extracted main.tex SHA256 490b67f8c627e7bc87c7d30971a3fcada92fd785a88a082075ba26843009e516. The cited upstream implementation in the manuscript's appendix is pinned at https://github.com/alizeisnotalice/john-nirenberg-lean/tree/4f973a7be52bab38ecfd4513e39e006464e5b7c9. Source copied by git archive from a matching clean local worktree; all upstream proof files are preserved. Pinned Lean 4.36.0 and mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, nine-package lock.

| Number | Literal content (article) | Upstream source / delta |
|---|---|---|
| Thm 1.1 | d≥1, every axis-parallel finite positive-side cube Q, real f∈L¹(Q), ordinary full B_Q in (0,∞), all λ>0; strict two-sided tail about f_Q ≤2 exp(−(log2)/2^20·λ/B_Q(f)) | Existing independent `JohnNirenbergStatement.Challenge.Explicit`; exact `Solution.explicit_bound` plus `answer` and full actual `johnNirenberg`. Main source scope correct. Need new independent source replay, not claim based on upstream badge alone. |
| Prop 2.1 | Any finite family of distinct dyadic parents with mean≤t21, arbitrary ancestor overlaps; `∑|E_U|≤2^-3/8(3/4 |B19|+3/16 |B20|+1/16 |B21|)` | Upstream `PackingFor` only specialized first-crossing tree; new `FamilyPacking.arbitrary_packing` extends complete square to arbitrary finite family; `AuditTargets.selected_union_volume` and `arbitrary_packing_unions` check actual union volume despite null boundaries. |
| Prop 3.1 | Retained losses at all three thresholds, common horizon d·3^-n≤2^-10·2^-d, a≤b; coefficients 1/2,1/4,1/4, mass floor (1−2^-5)/3 | `Three.mass`, actual `Enough`, all binary Boolean inputs, precise unnormalized sums; `horizon_literal` proves equivalence of the exact two horizon expressions. |
| Prop 3.2 | One parent actual exp test G, coordinate jumps, three energy inequalities with exact e_m and strict weighted e_m<2^-8 | `Three.parent_energy`, `Three.energy`, actual finite product coordinate laws; new `hold_erasePath`, `oneBasedSlice_succ`, `edge_literal`, and `jump_energy_literal` identify the actual other-coordinate path marginal and one-based reveal time; strict rational `weighted_error_strict`, because original `weighted_error` only non-strict. |
| Prop 3.3 | Arbitrary finite family of distinct dyadic parents, any Boolean child unions, common finite ternary horizon; unnormalized actual L² norm squared ≤(7+√2)∑volume×energy | Original `tensorEstimate` stops at first-crossings and uses fixed `pick`. New `AllDyadic`, `FamilyTensor.arbitrary_tensor` cover all members, no assumption on ancestors, independent u per parent. |
| Lem 3.4 | Exact test pairing on B_m for all 3 cutoffs: normalized integral ≥E G^(m)−3k/(2L)·a/b | `Three.pairing_lower` equivalent after multiplication by positive parent volume; normalizes by actual `Cube.real_pos`. |
| Remark 3.5 | Same rate and prefactor using just dyadic subcubes + all their ternary descendants, any common positive bound | Original `Normalized` tests all subcubes. New `GridCore.GridTest`, `GridTests`, `GridRemark.grid_remark` thread exact dyadic and ternary membership through the real proof, no global bound hidden. |
| Lem 4.1 | Nonnegative u on arbitrary finite independent uniform sign coordinates; all σ≥0; s from 1/4 through t≤1, 1<q≤3/2, p=1+s/t·(q−1); clipped moments `||W_s||q ≤ ||W_t||p` | `Masks.Change.norm_bound` even arbitrary real u, independent letters actual finite laws. |
| Lem 4.2 | Boolean u, exact p=13/9, w=13/10, ε=2^-9/2, E U_{1/4}^p≤Φ(x) | `Masks.boolean_moment`, `Mesh.Φ`, complete closed interval kernel rational certificates. |
| Lem 5.1 | Tangent at any 0<A≤7/8, 0<t≤A²/2^15, σ≤A²/(3·2^11), βt≤x≤1, β=2^1/5, c0=1+2^-10, exact C_A,D_A | Upstream `Three.tangent` covers stronger rational lower 147/128·t≤x; `tangent_literal` expresses manuscript β. |
| Lem 5.2 | Any positive N and m=19,20,21; normalized occupation flow F_N(δ_m)≤2^[-2-(3+17(m−20))/128] | Upstream `Grid.final_bound`, `grid_bound` with `endpoint` given fixed grid index. New `cap_literal` and `flow_literal` witness exponent equality; unnormalized form additionally handles density zero. |
| Lem 6.1 | Two entropy/exponential inequalities for any x,y,c≥0, sum3, x+y≥2, v>0 | `Entropy.triple` and `Entropy.change_bound`; new `triple_literal` joins the two precise inequalities. |
| Lem 6.2 | Scalar damped energy for 0≤z≤b(1−b), v=ρz, exact η,D0 | `Three.scalar_energy` with `damp` and `charge` literal equivalent. |
| Lem 7.1 | Arbitrary finite product probability spaces, any finite family L² functions, ξ_ji≥1 with coordinatewise ∑ξ^-1≤K; Var sum≤K∑[Var+∑(ξ−1)E_{-i}Var_i] | Original `Tensor.variance_sum` only a finite homogeneous Law. New `ProductVarianceBase`, `ProductVariance.weighted_product_variance_literal` use real Bochner integrals, arbitrary dependent product coordinate types, true Measure.pi, actual MemLp 2 and Fubini, not a finite-discrete surrogate. |
| Lem 7.2 | One-cut credit terminal and recursive inequalities; outside remains outside children | `Tensor.credit_terminal`, `credit_step`, `inactive_child` and new `cut_literal` align exact interior formula and fair branch average; `cut_stays_outside` verifies both exterior descendants. |

There are **15 numbered environments** total: one theorem, four propositions, nine lemmas (14 theorem/proposition/lemma conclusions), and one numbered remark. The table enumerates all fifteen; the fourteen theorem/proposition/lemma conclusions and the numbered remark are all included. The following internal results additionally identify actual finite certificate verification, parent energy, scalar cut and K coefficients, etc., but are not extra paper-number counts. Each new proof remains provisional until its source compiles and imports transitively with only the three standard axioms. Existing upstream core is not a substitute for the manuscript's missing scopes. No public push, no manuscript changes, no Palomar execution.

## Local actual build status at 12:50 Beijing

All original v2 numbers have direct proof declarations. The added modules have each been individually checked by the Lean elaborator on the exact pinned dependency graph. Final combined PaperV2.lean guards: 18/18 exact axiom lists [propext, Classical.choice, Quot.sound], exit 0 (umbrella-2.log). In particular, Lemma 7.1 uses Mathlib's actual Measure.pi, coordinate replacement with a measure-preserving map proved on rectangles, Bochner Fubini for conditional averages/commutation, genuine L² Jensen/projection identity, and finite-family weighted martingale telescoping. No finite-discrete restriction remains. No prohibited proof construct in supplied Lean sources; the integer witnesses in original baseline are checked by decide +kernel. The baseline's original source-level verification is supplemented here but the fresh source-only replay of all original and supplemental modules together has not yet been performed; that is reserved for independent root replay. No public release or Palomar action.

## Final local joint audit

The independent scope review found no unresolved semantic weakening in the
fifteen numbered environments. The additional AuditTargets module was then
compiled successfully, including literal selected-child union volume,
arbitrary-family union packing, other-coordinate marginal averaging,
one-based reveal-time and jump-energy identity, exact original horizon,
and exterior-cut persistence.

The final joint guard verifies 26 named declarations, of which 25 use exactly
propext, Classical.choice, Quot.sound and one (hold_erasePath) uses only
propext, Quot.sound. These are 15 paper-numbered environments plus explicit
alternative representations, conjuncts, and interfaces, **not 26 research
results**. The 129 local-source inventory and all nine locked dependencies
also passed the source-only replay's static preflight. Full independent
cold source replay remains pending; it is not inferred from this preflight
or the prior baseline CI.
