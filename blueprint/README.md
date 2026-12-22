# Proof blueprint

[Read online](https://alizeisnotalice.github.io/john-nirenberg-lean/blueprint/) ·
[Dependency graph](https://alizeisnotalice.github.io/john-nirenberg-lean/blueprint/dep_graph_document.html) ·
[PDF](https://alizeisnotalice.github.io/john-nirenberg-lean/blueprint.pdf)

The blueprint is a guide to the checked proof. Its edges describe the mathematical
dependencies between selected results. The full import graph is in the Lean sources.

1. [Cubes and normalization](src/chapter/cubes.tex) covers the two formulations, normalization and differentiation.
2. [A Boolean selection and three cutoffs](src/chapter/mass.tex) follows the moment estimate and the choice of one finite horizon per dimension.
3. [Summing across parent depths](src/chapter/energy.tex) gives the energy and variance bounds. See also the [tensor proof guide](tensor.md).
4. [First passage and the two-sided tail](src/chapter/decay.tex) combines the three tests and closes the recurrence.

## Building locally

From the repository root, build the Lean project first. The additional tools are
Python 3.12 or 3.13, Graphviz with its development headers, and a TeX installation
with pdfLaTeX, Latin Modern and latexmk. In an activated Python virtual environment run

```sh
python -m pip install -r blueprint/requirements.txt
leanblueprint pdf
leanblueprint web
python -B Tools/build_site.py
python -m http.server 8000 --bind 127.0.0.1 --directory _build
```

The site builder asks Lean to resolve every name emitted in
`blueprint/lean_decls`. It reads source positions from the compiler's
`.ilean` files, builds the searchable declaration index and checks local links.
The published site links to the commit that produced it. Generated outputs
are excluded from Git.
