# Rebuilding the evidence

Lean proves the classification, the exact and geometric border ranks for all nonzero weightings, and both support minima. The formal closure is defined by polynomial vanishing over the algebraic closure.

## Lean

Use Bash, Git, elan and a SHA-256 utility (`sha256sum` or `shasum`). The project pins Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Allow several GB for the Mathlib cache. Run from the repository root.

```sh
lake exe cache get
bash scripts/verify.sh
```

The script compares proof sources with [their hashes](evidence/lean.sha256), then compiles in dependency order in a fresh temporary directory. It checks compiler diagnostics and reviews the printed axiom reports against a short list of standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The entry point is [check.sh](lean/weighted-blocks/check.sh). A plain `lake build` does not run these checks.

The [release log](evidence/lean.log) records the checker run with the pinned Lean compiler and an existing matching Mathlib installation. Paths and build times may differ. Review especially the theorem types and definitions linked from the [README](README.md). The logs alone are insufficient to validate a proof.

For the closure convention read [WBase.lean](lean/weighted-blocks/WBase.lean). The test is transposed in Lean. The kernel calculation avoids a symbolic determinant expansion. The fixed-pivot proof in Section 5 avoids generic parameters in the exact obstruction.

## Typeset the paper

The [Markdown source](paper/paper.md) includes the bibliography and disclosure. The PDF additionally uses the author, title and running heads in [results.json](metadata/results.json). Use Python 3.11, Pandoc 3, and a full TeX Live installation with pdfLaTeX.

```sh
python3 -m venv .venv
.venv/bin/pip install -r paper/requirements.txt
.venv/bin/python paper/render.py
```

The typeset output can differ in font metrics, PDF metadata and line breaks across installations.
