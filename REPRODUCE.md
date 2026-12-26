# Reproduce the complete v2 numbered proof

The public article is [Hexagon 2612.05986v2](https://hexagonmath.org/2612.05986v2).
The original cited repository commit is 4f973a7be52bab38ecfd4513e39e006464e5b7c9.
All original proof-source bytes are preserved. The supplement contains 15
manuscript-numbered environments (14 theorem/proposition/lemma conclusions
and Remark 3.5) and explicit literal-representation lemmas.

## Source-only replay (one verification command)

Use Lean 4.36.0 with the exact nine-package revisions in lake-manifest.json.
If the dependency cache is not already provisioned, from this directory run
the normal Lean package setup:

    lake exe cache get

Then the complete independent source replay is:

    python3 Tools/replay_v2_checked.py --lean "$(elan which lean)" --out .replay-v2-fresh

The output directory must be empty or nonexistent. To reuse an already
provisioned exact package cache, add --packages-root /path/to/pinned/packages.
The replay validates every dependency Git revision and clean tracked sources,
checks the complete local import graph, rejects proof bypasses, and starts
with an isolated output-only LEAN_PATH containing **no existing local project
proof artifacts**. Every one of the 129 local Lean sources is elaborated
serially with the official Lean executable. The integer witnesses are
checked by Lean's own kernel, not by Python. The script then runs a fresh
direct declaration audit against just those emitted local artifacts.

The expected final source replay output reports all 129 local modules
and 26 uniquely named theorem-level standard-axiom checks. The 26 checks
cover the 15 numbered statements, three extra base conjunct/interface
checks, and eight precise literal-representation equivalences. One check
uses only propext and Quot.sound; all other currently observed lists are
propext, Classical.choice, Quot.sound.

The option --plan carries out the static dependency/import/source/roster
preflight without invoking Lean, writing proof artifacts, or certifying
proofs. A plan PASS is not a proof build.

Alternatively, lake build compiles all default libraries (including
PaperV2); lake env lean PaperV2.lean displays and guards the same
numbered-result theorem interfaces. An optional further check after a
full Lake build is lake env leanchecker --fresh -v PaperV2.

## Scope and verification chronology

The independent clean source-only replay completed on 2026-12-26.
All 129 source modules compiled with Lean 4.36.0 and the nine pinned
dependency revisions; all 26 direct axiom audits passed. No previous
project proof artifact was imported. See the [complete replay
log](verification/independent-source-replay-20261226.log) and
[independent scope audit](verification/independent-mathematical-audit.md).
This is an independent reproducibility check, not a claim of journal
peer review or third-party registry acceptance.

The archive's SHA256SUMS covers all supplied source and evidence files
except the manifest itself. Verify it before any rebuild, e.g.
shasum -a 256 -c SHA256SUMS on macOS, or sha256sum -c SHA256SUMS on Linux.

For the precise fifteen-item scope, see RESULT_MAP.md. For public earlier
claims (including the separate geometric John–Strömberg-pair work), see
PRIOR_SCOPE.md. No claim about optimal numerical multipliers or priority
is inferred from source verification.
