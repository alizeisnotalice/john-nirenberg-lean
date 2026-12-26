# Independent scope audit — Hexagon 2612.05986v2, John–Nirenberg for cubes

*Historical scope review conducted before the final cold source replay. The replay subsequently passed all 129 modules and 26 checks on 2026-12-26; see [replay evidence](independent-source-replay-20261226.log).*

**Scope.** Read-only mathematical/source audit of the pinned public manuscript and supplemental Lean definitions/proofs. No Mac Lean compiler or native Codex inference was run by this reviewer, and no manuscript/public repository was modified. The primary formalization agent owns the single local compiler. The independent full source-only replay remains the root's acceptance step.

## Provenance and count

- Public version: <https://hexagonmath.org/2612.05986v2>.
- Locked PDF SHA256 `388936a1b25fe5ec6111ca46ede513d9fc179274921958d3c799604fe0147864`.
- Locked source archive SHA256 `eb21f51bf232ef95272fd08e2824a427903f3af25cc98ff16d4f8903476085f5`.
- Exact extracted `sources/main.tex` SHA256 `490b67f8c627e7bc87c7d30971a3fcada92fd785a88a082075ba26843009e516`.
- Upstream source pin: john-nirenberg-lean `4f973a7be52bab38ecfd4513e39e006464e5b7c9`; formalization uses Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, all nine package revisions.
- **15 numbered environments:** 14 theorem/proposition/lemma statements and one numbered Remark 3.5. This follows directly from the shared counter declaration at TeX lines 26–31 and 15 environments at the line numbers below. The earlier count of 14 *including* the remark was an off-by-one, now corrected in the primary scope map. Auxiliary declaration counts are not paper-result counts.

## One-to-one exact manuscript scope

The paths below are relative to `formalization/`. The old upstream implementation is preserved but not treated as evidence for missing generality. New proofs where required restore the full literal scope.

| Original | Actual declaration(s) | Independent scope/quantifier assessment |
|---|---|---|
| Theorem 1.1, line 100 | `JohnNirenbergStatement.explicit_bound`, `answer`; `JohnNirenbergStatement/{Challenge,Solution}.lean` | **Exact.** Independent statement quantifies absolute prefactor 2 and exponent log(2)/2^20, before all d≥1 and all centers and positive radii. Actual Lebesgue measure on Fin d→ℝ, real IntegrableOn f, strict tail >λ, true seminorm as supremum over **every** contained positive-radius cube (including the ambient cube), not just grid cubes. `region_eq`, `average_eq`, `deviation_eq`, `seminorm_eq` identify both directions with the actual proof. Closed/open cube boundary convention is null via `Cube.core_ae`. |
| Proposition 2.1, line 226 | `PaperV2.arbitrary_packing`, `arbitrary_packing_grid` in FamilyPacking | **Exact full finite-family scope.** Finset of actual cubes means distinct parents, with independent membership in dyadic descendants and only their own low means. No ancestor mean bound, pairwise disjointness or first-crossing-tree restriction. Coeff=2^(−3/8), shifts L=2^12, 3/4,3/16,1/16 and physical level sets. Retain all terms through actual square completion. The selected child volume sum equals the measure of their union using disjoint open cores and null faces. Separate AuditTargets now explicitly exposes this equality and `arbitrary_packing_unions`; compiler status tracked below. |
| Proposition 3.1, line 375 | `Three.mass`, `exists_depth`, `Enough` (Mass.lean), `Paths.mean_total`, `CellFunction.mean_acc` | **Exact.** Actual independent uniform ternary path law, Boolean selection arbitrary, density a≤b, b=2^(−11/2). Horizon (1/3)^n d ≤ (1/2)^10 (1/2)^d, chosen only from d, including density 0. Exact weighted retained losses δ19,δ20,δ21 with weights 1/2,1/4,1/4 and mass floor (1−2^−5)/3. `terminal` uses genuine hidden-count expectation and lower positive Boolean density; no assumed horizon consequence. |
| Proposition 3.2, line 410 | `Three.parent_energy` (ParentEnergy.lean), `PaperV2.weighted_error_strict` (NumberedScalar.lean) | **Exact.** Actual energy gainSq+η jumpEnergy, same G from all losses, G^(m) from kept losses, expected H^(m) from acc, project hidden=actual density. `Budget.error` is the original exact logarithmic coefficient, D=k/4, η=5/128, k=3/(1−b). The strict inequality is separately proved, not weakened to ≤. `Slice.hold` overrides every letter of the chosen coordinate, so the sum `edgeSum` over zero-based j=0,…,n−1 is literal one-based j=1,…,n. `InsertionCost.root_size`, `root_credit`, `edge_avg`, and `root_budget` identify physical jump magnitude and exactly η·(1/2)·3^(−j). Separate AuditTargets explicitly proves marginal averaging/index correspondence. |
| Proposition 3.3, line 421 | `PaperV2.arbitrary_tensor`, `full_tensor` (FamilyTensor.lean), AllDyadic | **Exact and stronger selection scope.** Arbitrary Finset of distinct dyadic parents, actual independently chosen selection functions u(P), any common finite n; actually the tensor estimate allows arbitrary real u, hence Boolean children. Proof expands full finite tree, sets unused parents to zero, no assumed hierarchy of chosen parents. Unnormalized true integral ∫_Q W² with integrability of the square equals L² norm squared for these measurable finite step functions. K=7+√2 exactly. `LabelGeometry.label_spec`, `label_half`, `CellFunction.mean_word`, `Insertion.root_square`, `Subdivision.core_ae` identify finite labels and jumps with genuine physical restriction. Not a purely symbolic “tensor estimate” receiver. |
| Lemma 3.4, line 438 | `PaperV2.pairing_literal` (LiteralTargets.lean), `Three.pairing_lower` | **Exact.** True ∫ indicator of level over the full cube, divided by positive parent volume. Parent mean ≤s−shift21, actual chosen high children, m 19–21, all n. Exact retained expected test and 3k/(2L)·a/b error. The required inequality follows from actual selection density and parent pairing. |
| Remark 3.5, line 506 | `PaperV2.grid_remark`, `normalized_grid_tail`, `firstPassage_grid`, GridCore/GridTests | **Exact and distinct from the main full-BMO proof.** GridTest is ∃ dyadic P within Q and ternary desc U of P, including each root. GridNormalized has only those oscillation bounds; the actual packing, first-passage proof and tail receiver are rebuilt with these bounds. Given any common positive B and actual integrable f, same strict tail, same prefactor/rate. No hidden full BMO hypothesis. |
| Lemma 4.1, line 524 | `PaperV2.mask_literal`, `Masks.Change.norm_bound` | **Exact (stronger sign scope).** Actual finite independent uniform signs and masked product law; reveal probability s,t∈[1/4,1], s≤t, 1<q≤3/2; p=1+s/t(q−1). `clip c x=max(x−c,0)`; Law.lp actual finite probability average. Formal theorem even permits arbitrary real u and real σ, thus includes stated nonnegative u, σ≥0. |
| Lemma 4.2, line 603 | `Masks.boolean_moment`, BooleanMoment.lean; MomentCheck.lean, GapSplit.lean | **Exact.** Boolean predicate ∀v,u(v)=0∨u(v)=1, mean density over fair tensor. `quarter`=1/4, p=13/9, Mesh.Φ(x)=x^(13/10)(1−ε+εx^(1/2)), ε=(1/2^9)^(1/2)=2^(−9/2). Induction over all d, full endpoint/degenerate cases, certified numerical inequalities are rational checks inside Lean, not external numerical assumptions. |
| Lemma 5.1, line 760 | `PaperV2.tangent_literal`, `Three.tangent`, TangentGap.lean | **Exact.** All 0<A≤7/8, 0<t≤A²/2^15, σ fixed by context =2^−17 and bounded by A²/(3·2^11), βt≤x≤1 with β=2^(1/5). Exact C_A,D_A and c₀=1+2^−10. Underlying proof uses even weaker rational lower 147/128 times t; bridge proves lower ≤β, not an assumed tangent. |
| Lemma 5.2, line 809 | `PaperV2.cap_literal`, `flow_literal`, `Three.grid_bound`, CutoffFlow.lean | **Exact.** Every N natural (includes required N≥1), m∈{19,20,21}, A*_m=2^[−2−(3+17(m−20))/128], not merely rounded cap. `flow` conditional average of clipped next density with current a_j≤δm. `acc N` expected finite occupation sum. The bound is stronger unnormalized form (right-hand side multiplied by actual density a); dividing by a>0 in the manuscript's context gives F_N exactly. No finite iteration cutoff beyond quantified N. |
| Lemma 6.1, line 905 | `PaperV2.triple_literal`, `Three.Entropy.triple`, `change_bound` | **Exact.** All nonnegative x,y,c, x+y+c=3, x+y≥2, v>0; both original inequalities in one conjunction. Actual Real.log, zero-log convention x log x=0 at x=0, exact exponential and constants. |
| Lemma 6.2, line 976 | `PaperV2.scalar_literal`, `Three.scalar_energy`, ScalarEnergy.lean | **Exact.** z∈[0,b(1−b)], v=ρz, ρ=k/b, D₀=k/4, `charge` exactly the manuscript's 3/2(1−e^(−v))²(1+e^(−2v)) log(b/z²) with zero at z=0 by Real.log semantics and gain. The bridge expands damp²=e^(−2ρz) and joins original terms, not an approximation. |
| Lemma 7.1, line 1055 | `PaperV2.Product.weighted_product_variance_literal`, `weighted_product_variance`, ProductVarianceBase.lean | **Exact general product probability, not finite-discrete.** Arbitrary finite d≥1, arbitrary possibly distinct measurable spaces Ω_i, arbitrary actual probability measures μ_i, actual Mathlib Measure.pi μ, finite arbitrary type J, true MemLp 2 of real functions. Coordinatewise reciprocal sums and ξ≥1, K≥0 deduced from the original hypotheses (not an extra sign condition). `replace_preserving` proves measure preservation from measurable rectangles. `smooth`, `smooth_L2`, `smooth_comm`, `variance_split`, `part_contract`, `part_eq_conditional` carry Bochner integration and L² identities; `weighted_part` is true weighted Cauchy–Schwarz; `partial_estimate` inducts on coordinate support. Final theorem uses actual ProbabilityTheory.variance and integral over product/dummy removed coordinate expectation. No finite sample/conditional variance hypothesis substituted. |
| Lemma 7.2, line 1151 | `PaperV2.cut_literal`, `cut_outside`, `Three.Tensor.credit_terminal`, `credit_step`, `inactive_child` | **Exact.** Active cut 0<p<1 and admissible weight ξ≥1, near-center weight=1 as established by the manuscript preceding rule. Exact B coefficient, tent(p), V(p), fair branch average under actual restriction and next weight. Outside conditions shown independently in the proof and explicitly exposed by supplemental `cut_stays_outside`. No assumed terminal/recursive credit inequalities. |

## Literal child-union & jump/marginal additions

The original source representation of selected volumes and jump energies is already mathematically equivalent; for explicit auditability the separate `PaperV2/AuditTargets.lean` exposes:

1. `selected_union_volume`: actual closed-child union measurable volume equals sum of selected volumes, because each child agrees a.e. with its disjoint core.
2. `arbitrary_packing_unions`: the exact proposition with volume of these unions, for arbitrary finite families.
3. `hold_erasePath`, `oneBasedSlice_succ`, `edge_literal`, `jump_energy_literal`: the chosen coordinate is absent from OtherPath; `avgOtherPath` is the exact marginal (product average of a function that depends only on the erased path). Pinning removes every original coordinate letter. The literal one-based index and fair-sign factor are explicit without any new assumptions. Existing `root_size` and `root_credit` identify actual geometric cut distance/size independently.
4. `horizon_literal`: original finite-horizon constants, and `cut_stays_outside`: actual geometric exterior invariance (not merely the consequent coefficient=0).

The reviewer drafted these wrappers and handed the file to the primary agent for real compiler validation. The corrected module subsequently passed the actual Lean compiler (logs/AuditTargets-4.log); all eight declarations are now integrated in the umbrella. They do not replace the independently read substantive proof.

## Source-only replay audit

The original replay already rebuilds local proof modules into a separate output directory and checks dependency source pins. The separate `formalization/Tools/replay_v2_checked.py` improves portability and rejection of false positives:

- Optionally use explicit `--packages-root` holding exact pinned external dependency caches, never prior local proof artifacts. All nine git HEADs and tracked clean source states are checked before and after replay. Cli is a tooling-only package; external proof imports must have actual cached artifacts.
- Static complete source inventory and topological import-order inspection; reject missing local imports, cycles, symlinked proof sources and unrecognized import syntax. Strip nested comments, scan actual code for axiom/opaque declarations and forbidden proof bypasses, including unsafe, sorry/admit, native_decide, unsafeCast, trustCompiler, etc.
- Exact required theorem declaration roster (18 initial direct endpoints, plus the five literal endpoints when present); no mere lower-bound on reported count. Source files and lock hashes checked unchanged throughout replay.
- Build one local module at a time, explicit Lean v4.36.0 binary and single thread; fresh proof-directory LEAN_PATH and only pinned external cache paths, never any author's local build. No compiler started in --plan.
- Final direct audit generated from exact names in a new file importing the freshly built PaperV2 artifact. Check exactly one report per required declaration, no extra/missing/duplicate, only propext/Classical.choice/Quot.sound (or an empty dependency list). No stale log reuse.

Static checks before addition: 128 local proof modules, 18 unique direct audit endpoints, no forbidden constructs, no missing local imports. With AuditTargets integrated, the checked static preflight now passes: 129 local modules, 33 direct external imports, 26 unique axiom targets; all nine dependency pins in the fresh shared cache independently match. The original combined umbrella had 18/18 direct standard-axiom reports, including literal arbitrary product L² variance, exit 0, tracked in logs/umbrella-2.log. Retain root's independent clean build as final publication gate.

Example independent replay after final frozen source is exported (adapt exact dependency/toolchain locations on another computer):

```sh
python3 Tools/replay_v2_checked.py --plan \
  --packages-root /path/to/exact-pinned-packages \
  --lean /path/to/Lean-4.36.0/bin/lean
python3 Tools/replay_v2_checked.py --out /path/to/fresh-empty-build \
  --packages-root /path/to/exact-pinned-packages \
  --lean /path/to/Lean-4.36.0/bin/lean
```

These instructions assume the exact external caches; the source-only freezer must include lock, script and all proof source modules, not private research logs or author proof caches.

## Conclusion

Every numbered result has a genuine direct proof endpoint or a mathematically exact identification with actual underlying objects, with arbitrary family/finite horizon/jump/path/full product probability/grid-only issues addressed. No core theorem assumption replacing the desired inequality was found in the reviewed statements. This is an independent source/scope assessment, not a substitute for a clean kernel replay. The literal wrappers were supplied for maximal semantic transparency, passed the primary agent’s local compiler and are included in the final checked replay.
